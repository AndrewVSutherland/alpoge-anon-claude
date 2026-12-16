module
public import P.EffectiveVojtaInequality.SizeArithmetic.ArithmeticEffectiveFormCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.SizeCalculus
open MvPolynomial

private def supportCoeff_6 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem supportCoeffEqCoeff_4 {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : supportCoeff_6 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [MvPolynomial.notMem_support_iff.mp ha]

private theorem supportCoeffBound_12 {σ : Type} (P Q : MvPolynomial σ ℤ) : supportCoeff_6 (P + Q) ≤ supportCoeff_6 P + supportCoeff_6 Q := by
  classical
  rw [supportCoeffEqCoeff_4 (P + Q) support_add, supportCoeffEqCoeff_4 P Finset.subset_union_left,
    supportCoeffEqCoeff_4 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem supportCoeffLeNatAbs_10 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : supportCoeff_6 (monomial m c) ≤ c.natAbs := by
  classical
  rw [supportCoeffEqCoeff_4 _ support_monomial_subset]
  simp [coeff_monomial]

private theorem supportCoeffBound_16 {σ : Type} (P Q : MvPolynomial σ ℤ) : supportCoeff_6 (P * Q) ≤ supportCoeff_6 P * supportCoeff_6 Q := by
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [as_sum P, as_sum Q]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  have hzeroImpl : supportCoeff_6 (0 : MvPolynomial σ ℤ) = 0 := by simp [supportCoeff_6]
  rw [hPQ]
  calc _ ≤ ∑ a ∈ P.support, supportCoeff_6 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        Finset.le_sum_of_subadditive supportCoeff_6 hzeroImpl.le supportCoeffBound_12 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (Finset.le_sum_of_subadditive supportCoeff_6 hzeroImpl.le supportCoeffBound_12 _ _).trans
          (Finset.sum_le_sum fun b _ => (supportCoeffLeNatAbs_10 _ _).trans (Int.natAbs_mul _ _).le)
    _ = supportCoeff_6 P * supportCoeff_6 Q := by rw [supportCoeff_6, supportCoeff_6, Finset.sum_mul_sum]

private theorem boundedDegree {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem boundedDegree_7 {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : NatDegreeBoundedDegreeCondition g q) : NatDegreeBoundedDegreeCondition g' q :=
  ⟨hq.1.trans h, fun k => boundedDegree h (hq.2 k)⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {g g' : ℕ} (h : g ≤ g') {x : K}
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, boundedDegree h hb, hz⟩

private theorem boundedDegree_3 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (supportCoeffBound_16 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem boundedDegreeMvPolynomial_4 {σ : Type} {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : Bounded g (C m : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_C m).le.trans (Nat.zero_le _), ?_⟩
  change supportCoeff_6 (C m : MvPolynomial σ ℤ) ≤ 2 ^ g
  rw [supportCoeffEqCoeff_4 _ (s := {0}) (by rw [C_apply]; exact support_monomial_subset), Finset.sum_singleton,
    coeff_zero_C]
  exact hm

private theorem polynomialMvPolynomial_37 {σ : Type} {n : ℕ} (hn : 1 ≤ n) {c : MvPolynomial σ ℤ} (hc : Bounded n c) :
    NatDegreeBoundedDegreeCondition n (Polynomial.X - Polynomial.C c) := by
  refine ⟨by rw [Polynomial.natDegree_X_sub_C]; exact hn, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa [Bounded] using hc
  · simpa using boundedDegreeMvPolynomial_4 (σ := σ) (g := n) (m := 1) (by simp [Nat.one_le_two_pow])
  · have h0 : (Polynomial.X - Polynomial.C c : Polynomial (MvPolynomial σ ℤ)).coeff (k + 1 + 1) = 0 := by
      simp [Polynomial.coeff_X]
    rw [h0]
    simpa using boundedDegreeMvPolynomial_4 (σ := σ) (g := n) (m := 0) (by simp)

private theorem polynomialEqZero_16 (hM : PolynomialMvPolynomialCondition_5) (hC : MatrixMvPolynomialCondition_11) {τ K : Type} [Field K] (y : τ → K)
    (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ)) (α β : K) (hV : V.Monic) (hW : W.Monic) (hVbImpl : NatDegreeBoundedDegreeCondition n V)
    (hsizeInProof_2 : NatDegreeBoundedDegreeCondition n W) (hα : V.eval₂ (aeval y).toRingHom α = 0) (hβ : W.eval₂ (aeval y).toRingHom β = 0) :
    (∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ NatDegreeBoundedDegreeCondition ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α + β) = 0) ∧
    ∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ NatDegreeBoundedDegreeCondition ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α * β) = 0 := by
  obtain ⟨N, S, P, hN, hSP, hS, hP⟩ := hM y n V W α β hV hW hVbImpl hsizeInProof_2 hα hβ
  have hle : (Fintype.card (Fin N) + 2 * n + 1) ^ 2 ≤ (n ^ 2 + 2 * n + 1) ^ 2 := by
    rw [Fintype.card_fin]; exact Nat.pow_le_pow_left (by omega) 2
  exact ⟨⟨S.charpoly, S.charpoly_monic, boundedDegree_7 hle (hC S (2 * n) fun i j => (hSP i j).1), hS⟩,
    ⟨P.charpoly, P.charpoly_monic, boundedDegree_7 hle (hC P (2 * n) fun i j => (hSP i j).2), hP⟩⟩

private theorem mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

private theorem bLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans ((Nat.le_add_right _ 2).trans (mulLePow_3 hG _))

private theorem coeffLeCard {G : ℕ → ℕ} (hG : ValuationCondition G) {m x : ℕ} (hm : m ≤ x) (hx : 2 ≤ x) :
    (m ^ 2 + 2 * m + 1) ^ 2 ≤ G x := by
  have h1 : (m ^ 2 + 2 * m + 1) ^ 2 = (m + 1) ^ 4 := by ring
  rw [h1]
  exact ((Nat.pow_le_pow_left (by omega : m + 1 ≤ x + 2) 4).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 x)

theorem expIdentityLeTrans : ArithmeticEffectiveFormCondition_19 := by
  intro cardFinset_3 expIdentity_325 hC hM expIdentity_35 G G' hL E g a b ha hb
  have hG := hL.1
  set n0 := g * g + 1 with hn0Impl
  set n1 := (n0 ^ 2 + 2 * n0 + 1) ^ 2 with hn1
  set n2Impl := (n1 ^ 2 + 2 * n1 + 1) ^ 2 with hn2
  have hByIdentity_664 : n0 ≤ G g := by
    refine le_trans ?_ (hG.2 g)
    calc n0 ≤ (g + 2) ^ 2 := by rw [hn0Impl]; nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hLeSumOfSubadditive_2 : n1 ≤ G (G g) := coeffLeCard hG hByIdentity_664 (by have := mulLePow_3 hG g; omega)
  have hLeSumOfSubadditive_3 : n2Impl ≤ G (G (G g)) := coeffLeCard hG hLeSumOfSubadditive_2 (by have := mulLePow_3 hG (G g); omega)
  have hIndepGt : (n2Impl + 2) ^ 2 ≤ G' g := by
    have h4 : (n2Impl + 2) ^ 2 ≤ G (G (G (G g))) := by
      have h3 := mulLePow_3 hG (G (G g))
      exact ((Nat.pow_le_pow_left (by omega : n2Impl + 2 ≤ G (G (G g)) + 2) 2).trans
        (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 _)
    have hPowEqLeTrans_5 : G (G (G (G g))) ≤ G^[99] g := by
      rw [show 99 = 95 + 4 from rfl, Function.iterate_add_apply]
      exact bLePow_3 hG 95 _
    exact h4.trans (hPowEqLeTrans_5.trans (hL.2 g))
  have hg0 : 2 * g ≤ n0 := by rw [hn0Impl]; nlinarith
  have h01Impl : n0 ≤ n1 := by rw [hn1]; nlinarith
  have h12 : n1 ≤ n2Impl := by rw [hn2]; nlinarith
  have hT : n2Impl ≤ (n2Impl + 2) ^ 2 := by nlinarith
  have hLeSumOfSubadditive : 1 ≤ n0 := by omega
  obtain ⟨hia, hy, hm⟩ := cardFinset_3 E.y g a
  replace hia := hia ha
  refine ⟨?_, ?_, algOfSize (by omega) hia.1, algOfSize (by omega) hia.2,
    fun i => algOfSize (by omega) (hy i), fun m hm' => algOfSize (by omega) (hm m hm')⟩
  all_goals
    obtain ⟨caImpl, Wa, hca, hLogIdentity_93, hWa, hCharpolyMonic_2, hCharpolyMonic⟩ := expIdentity_325 E g a ha
    obtain ⟨cbImpl, submoduleInProof_29, hcb, hSubmodule_20, hsizeInProof_2, hSubmodule_13, hSubmodule_19⟩ := expIdentity_325 E g b hb
    have hBoundedDegreeIdentity_15 : NatDegreeBoundedDegreeCondition n0 Wa := boundedDegree_7 (by omega) hCharpolyMonic_2
    have hSubmoduleEqBoundedDegree : NatDegreeBoundedDegreeCondition n0 submoduleInProof_29 := boundedDegree_7 (by omega) hSubmodule_13
    have hc : Bounded n2Impl (caImpl * cbImpl) := boundedDegree (by omega) (boundedDegree_3 hca hcb)
    have hc0 : aeval E.y (caImpl * cbImpl) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hLogIdentity_93 hSubmodule_20
  ·
    have oneLeExpExp : ∀ c : MvPolynomial E.τ ℤ, (Polynomial.X - Polynomial.C c).eval₂ (aeval E.y).toRingHom
        (aeval E.y c) = 0 := fun c => by simp
    obtain ⟨-, U1Impl, extInProof, hPolynomialMonicXSubC, hPolynomialMonicXSubC_2⟩ := polynomialEqZero_16 hM hC E.y n0 Wa _ _ _ hWa (Polynomial.monic_X_sub_C cbImpl)
      hBoundedDegreeIdentity_15 (polynomialMvPolynomial_37 hLeSumOfSubadditive (boundedDegree (by omega) hcb)) hCharpolyMonic (oneLeExpExp cbImpl)
    obtain ⟨-, U2Impl, hU2Impl, hSubmodulePolynomial, hSubmodulePolynomial_2⟩ := polynomialEqZero_16 hM hC E.y n0 submoduleInProof_29 _ _ _ hsizeInProof_2 (Polynomial.monic_X_sub_C caImpl)
      hSubmoduleEqBoundedDegree (polynomialMvPolynomial_37 hLeSumOfSubadditive (boundedDegree (by omega) hca)) hSubmodule_19 (oneLeExpExp caImpl)
    obtain ⟨⟨U, hU, hUbImpl, mvPolynomialEval_44⟩, -⟩ := polynomialEqZero_16 hM hC E.y n1 U1Impl U2Impl _ _ extInProof hU2Impl hPolynomialMonicXSubC hSubmodulePolynomial hPolynomialMonicXSubC_2 hSubmodulePolynomial_2
    refine algOfSize hIndepGt (expIdentity_35 E.y n2Impl (caImpl * cbImpl) U (a + b) hc hc0 hU hUbImpl ?_)
    rw [← mvPolynomialEval_44, map_mul]; ring_nf
  ·
    obtain ⟨-, U, hU, hUbImpl, mvPolynomialEval_44⟩ := polynomialEqZero_16 hM hC E.y n0 Wa submoduleInProof_29 _ _ hWa hsizeInProof_2 hBoundedDegreeIdentity_15 hSubmoduleEqBoundedDegree hCharpolyMonic hSubmodule_19
    refine algOfSize hIndepGt (expIdentity_35 E.y n2Impl (caImpl * cbImpl) U (a * b) hc hc0 hU (boundedDegree_7 h12 hUbImpl) ?_)
    rw [← mvPolynomialEval_44, map_mul]; ring_nf

end Arithmetic.V.EffectiveForm.SizeCalculus
