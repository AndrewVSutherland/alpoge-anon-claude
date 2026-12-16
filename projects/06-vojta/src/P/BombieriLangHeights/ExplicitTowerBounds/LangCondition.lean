import P.BombieriLangHeights.ExplicitTowerBounds.Depth
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.BombieriLangHeights.DivisorialModels.LogNonneg

noncomputable section
namespace Arithmetic.TowerFactorials
open MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.ExplicitHeights.LiftLangCondition (boundedDegree algOfSize)

private theorem boundedDegree_3 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem boundedDegreeMvPolynomial_4 {σ : Type} {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : Bounded g (C m : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ g g 0 0).2.2.2.1 m hm

private theorem boundedDegree_7 {σ : Type} {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : NatDegreeBoundedDegreeCondition g q) : NatDegreeBoundedDegreeCondition g' q :=
  ⟨hq.1.trans h, fun k => boundedDegree h (hq.2 k)⟩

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

private theorem polynomialEqZero_16 (hM : SizeCalculus.PolynomialMvPolynomialCondition_5) (hC : SizeCalculus.MatrixMvPolynomialCondition_11) {τ K : Type} [Field K]
    (y : τ → K) (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ)) (α β : K) (hV : V.Monic) (hW : W.Monic)
    (hVbImpl : NatDegreeBoundedDegreeCondition n V) (hsizeInProof_2 : NatDegreeBoundedDegreeCondition n W) (hα : V.eval₂ (aeval y).toRingHom α = 0)
    (hβ : W.eval₂ (aeval y).toRingHom β = 0) :
    (∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ NatDegreeBoundedDegreeCondition ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α + β) = 0) ∧
    ∃ U : Polynomial (MvPolynomial τ ℤ), U.Monic ∧ NatDegreeBoundedDegreeCondition ((n ^ 2 + 2 * n + 1) ^ 2) U ∧
      U.eval₂ (aeval y).toRingHom (α * β) = 0 := by
  obtain ⟨N, S, P, hN, hSP, hS, hP⟩ := hM y n V W α β hV hW hVbImpl hsizeInProof_2 hα hβ
  have hle : (Fintype.card (Fin N) + 2 * n + 1) ^ 2 ≤ (n ^ 2 + 2 * n + 1) ^ 2 := by
    rw [Fintype.card_fin]; exact Nat.pow_le_pow_left (by omega) 2
  exact ⟨⟨S.charpoly, S.charpoly_monic, boundedDegree_7 hle (hC S (2 * n) fun i j => (hSP i j).1), hS⟩,
    ⟨P.charpoly, P.charpoly_monic, boundedDegree_7 hle (hC P (2 * n) fun i j => (hSP i j).2), hP⟩⟩

private theorem addLePow_154 {B k x : ℕ} (hB : 2 ≤ B) (h : x ≤ B ^ k) : x + 1 ≤ B ^ (k + 1) := by
  have h1 : 1 ≤ B ^ k := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  nlinarith

private theorem powBoundInProof_1953 {B k k' m : ℕ} (hB : 2 ≤ B) (hm : m + 1 ≤ B ^ k) (hk : 4 * k + 1 ≤ k') :
    (m ^ 2 + 2 * m + 1) ^ 2 + 1 ≤ B ^ k' := by
  have e : (m ^ 2 + 2 * m + 1) ^ 2 = (m + 1) ^ 4 := by ring
  rw [e]
  have h4 : (m + 1) ^ 4 ≤ B ^ (4 * k) := by rw [pow_mul']; exact Nat.pow_le_pow_left hm 4
  exact (addLePow_154 hB h4).trans (Nat.pow_le_pow_right (by omega) hk)

private theorem powLeLog {g n0 n1 n2Impl : ℕ} (h0 : n0 = g * g + 1) (h1 : n1 = (n0 ^ 2 + 2 * n0 + 1) ^ 2)
    (h2 : n2Impl = (n1 ^ 2 + 2 * n1 + 1) ^ 2) :
    1 ≤ n0 ∧ 2 * g ≤ n0 ∧ g + 1 ≤ n0 ∧ n0 ≤ n1 ∧ n1 ≤ n2Impl ∧ n2Impl ≤ (n2Impl + 2) ^ 2 ∧ (n2Impl + 2) ^ 2 ≤ (g + 2) ^ 200 := by
  have hB : 2 ≤ g + 2 := by omega
  have s0 : n0 + 1 ≤ (g + 2) ^ 2 := by rw [h0]; nlinarith
  have s1 : n1 + 1 ≤ (g + 2) ^ 9 := by rw [h1]; exact powBoundInProof_1953 hB s0 (by norm_num)
  have s2 : n2Impl + 1 ≤ (g + 2) ^ 37 := by rw [h2]; exact powBoundInProof_1953 hB s1 (by norm_num)
  have s3Impl : n2Impl + 2 ≤ (g + 2) ^ 38 := by have := addLePow_154 hB s2; omega
  refine ⟨by omega, by rw [h0]; nlinarith, by rw [h0]; nlinarith, ?_, ?_,
    (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by norm_num) _), ?_⟩
  · rw [h1, show (n0 ^ 2 + 2 * n0 + 1) ^ 2 = (n0 + 1) ^ 4 by ring]
    exact (Nat.le_succ n0).trans (Nat.le_self_pow (by norm_num) _)
  · rw [h2, show (n1 ^ 2 + 2 * n1 + 1) ^ 2 = (n1 + 1) ^ 4 by ring]
    exact (Nat.le_succ n1).trans (Nat.le_self_pow (by norm_num) _)
  · calc (n2Impl + 2) ^ 2 ≤ ((g + 2) ^ 38) ^ 2 := Nat.pow_le_pow_left s3Impl 2
      _ = (g + 2) ^ 76 := by rw [← pow_mul]
      _ ≤ (g + 2) ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem langCondition_17 : TowerFactorials.LangCondition_16 := by
  intro cardFinset_3 expIdentity_325 hC hM expIdentity_35 E g a b ha hb
  beta_reduce
  set n0 := g * g + 1 with hn0Impl
  set n1 := (n0 ^ 2 + 2 * n0 + 1) ^ 2 with hn1
  set n2Impl := (n1 ^ 2 + 2 * n1 + 1) ^ 2 with hn2
  obtain ⟨hLeSumOfSubadditive, hg0, hg1, h01Impl, h12, hT, hIndepGt⟩ := powLeLog hn0Impl hn1 hn2
  generalize (g + 2) ^ 200 = top at hIndepGt ⊢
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

end Arithmetic.TowerFactorials
