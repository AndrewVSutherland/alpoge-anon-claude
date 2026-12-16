import P.ArithmeticVariants.ExplicitTowerBounds.TowerConditionTowerCondition2
import P.ArithmeticVariants.EffectiveNumberFieldBounds.MvPolynomial

noncomputable section
namespace Arithmetic.PointsImpl.MvPolynomialCardCondition_8
open AbcStatement NumberField Height MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.V.BoundedDegreeImpl (mvPolynomialInProof_150 mvPolynomialIsHomogeneous_4 evalIdentity_43
  maxLeFinrank)
open Fintype (card)

section cardinalInProof_3

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem supportEqCoeff_5 {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : P.support ⊆ s) :
    ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset hs fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem supportBound_7 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [supportEqCoeff_5 (P - Q) (support_sub σ P Q),
    supportEqCoeff_5 P Finset.subset_union_left, supportEqCoeff_5 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa [coeff_sub] using Int.natAbs_sub_le _ _

theorem supportBound_3 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [supportEqCoeff_5 (P + Q) support_add,
    supportEqCoeff_5 P Finset.subset_union_left, supportEqCoeff_5 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le _ _

theorem supportBound_6 {σ α : Type} (S : Finset α) (f : α → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ i ∈ S, f i).support, ((∑ i ∈ S, f i).coeff a).natAbs ≤
      ∑ i ∈ S, ∑ a ∈ (f i).support, ((f i).coeff a).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportBound_3 _ _).trans (Nat.add_le_add_left ih _)

theorem supportIdentity_26 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    ∑ a ∈ (P * X i).support, ((P * X i).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  simp [coeff_mul_X]

theorem boundedDegreeRename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : Bounded g P) : Bounded g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using hP.2

theorem boundedDegree_31 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P)
    (hQ : Bounded g Q) (i : σ) : Bounded (g + 1) (Q * X i - P) := by
  refine ⟨(totalDegree_sub _ _).trans
    (max_le ((totalDegree_mul _ _).trans ?_) (hP.1.trans (by omega))),
    (supportBound_7 _ _).trans ?_⟩
  · rw [totalDegree_X]
    exact Nat.add_le_add_right hQ.1 1
  · rw [supportIdentity_26, pow_succ]
    have := hP.2
    have := hQ.2
    omega

theorem mvPolynomialLePow_6 {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (hP : Bounded g P) :
    ∑ s ∈ (mvPolynomialInProof_150 g P).support, |((mvPolynomialInProof_150 g P).coeff s : ℝ)| ≤ 2 ^ g := by
  classical
  have htermImpl : ∀ s, ∑ a ∈ (monomial (Finsupp.single none (g - s.degree)) (P.coeff s) *
      rename some (monomial s (1 : ℤ))).support, ((monomial (Finsupp.single none (g - s.degree))
        (P.coeff s) * rename some (monomial s (1 : ℤ))).coeff a).natAbs = (P.coeff s).natAbs := by
    intro s
    rw [rename_monomial, monomial_mul_monomial, mul_one]
    by_cases hc : P.coeff s = 0
    · simp [hc]
    · simp [support_monomial, hc]
  have hnatImpl : ∑ s ∈ (mvPolynomialInProof_150 g P).support, ((mvPolynomialInProof_150 g P).coeff s).natAbs ≤
      2 ^ g := by
    refine (supportBound_6 _ _).trans ?_
    simp only [htermImpl]
    exact hP.2
  calc ∑ s ∈ (mvPolynomialInProof_150 g P).support, |((mvPolynomialInProof_150 g P).coeff s : ℝ)|
      = ((∑ s ∈ (mvPolynomialInProof_150 g P).support, ((mvPolynomialInProof_150 g P).coeff s).natAbs : ℕ) :
          ℝ) := by
        push_cast [Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]
        rfl
    _ ≤ 2 ^ g := by exact_mod_cast hnatImpl

end cardinalInProof_3

section Quotients

variable {σ ν κ F : Type} [Field F]

def algebraMapIdentity_9 : σ ⊕ ν → σ ⊕ (ν ⊕ κ) := Sum.map id Sum.inl

theorem injectiveLead : Function.Injective (algebraMapIdentity_9 : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩

def castSuccEqLast {α : Type} (x : σ ⊕ ν → α) (u : κ → α) : σ ⊕ (ν ⊕ κ) → α :=
  Sum.elim (x ∘ Sum.inl) (Sum.elim (x ∘ Sum.inr) u)

theorem xIdentity_123 {α : Type} (x : σ ⊕ ν → α) (u : κ → α) :
    castSuccEqLast x u ∘ algebraMapIdentity_9 = x :=
  funext fun l => by cases l <;> rfl

theorem aevalIdentity_419 (x : σ ⊕ ν → F) (u : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (castSuccEqLast x u) (rename algebraMapIdentity_9 P) = aeval x P := by
  rw [aeval_rename, xIdentity_123]

theorem aevalIdentity_373 (x : σ ⊕ ν → F) (u : κ → F) (l : σ ⊕ ν)
    (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (castSuccEqLast x u) (pderiv (algebraMapIdentity_9 l) (rename algebraMapIdentity_9 P)) = aeval x (pderiv l P) := by
  rw [pderiv_rename injectiveLead, aevalIdentity_419]

theorem pderivEqZero_6 (k : κ) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (.inr k)) (rename (algebraMapIdentity_9 : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨l, -, hl⟩ := Finset.mem_image.1 (vars_rename _ P h)
  cases l <;> simp [algebraMapIdentity_9] at hl

theorem aevalIdentity_381 [Fintype σ] [Fintype ν] [Fintype κ] (x : σ ⊕ ν → F) (u : κ → F)
    (v : σ ⊕ ν → F) (v' : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    ∑ l, castSuccEqLast v v' l * aeval (castSuccEqLast x u) (pderiv l (rename algebraMapIdentity_9 P)) =
      ∑ l, v l * aeval x (pderiv l P) := by
  simp only [Fintype.sum_sum_type, pderivEqZero_6, map_zero, mul_zero, Finset.sum_const_zero,
    add_zero]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun t _ => congrArg (v (.inl t) * ·) (aevalIdentity_373 x u (.inl t) P))
    (Finset.sum_congr rfl fun j _ => congrArg (v (.inr j) * ·) (aevalIdentity_373 x u (.inr j) P))

def mvPolynomialInProof_374 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ) :
    ν ⊕ κ → MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ :=
  Sum.elim (fun i => rename algebraMapIdentity_9 (ρ i))
    fun k => rename algebraMapIdentity_9 (q k) * X (.inr (.inr k)) - rename algebraMapIdentity_9 (p k)

theorem tangentGt_2 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Fintype κ] [DecidableEq κ] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {p q : κ → MvPolynomial (σ ⊕ ν) ℤ}
    {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {u : κ → F} {v' : σ → κ → F} (hT : TangentImpl ρ x v)
    (hu : ∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k))
    (hv' : ∀ s k, aeval x (q k) * v' s k =
      ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) :
    TangentImpl (mvPolynomialInProof_374 ρ p q) (castSuccEqLast x u) fun s => castSuccEqLast (v s) (v' s) := by
  refine ⟨?_, ?_, fun s t => hT.2.2.1 s t, ?_⟩
  · rintro (i | k)
    · exact (aevalIdentity_419 x u _).trans (hT.1 i)
    · simp only [mvPolynomialInProof_374, Sum.elim_inr, map_sub, map_mul, aevalIdentity_419, aeval_X]
      exact sub_eq_zero.2 (hu k).2
  · set M : Matrix (ν ⊕ κ) (ν ⊕ κ) F :=
      Matrix.of fun i j => aeval (castSuccEqLast x u) (pderiv (.inr j) (mvPolynomialInProof_374 ρ p q i))
    have h11Impl : M.toBlocks₁₁ = Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) := by
      ext i j
      exact aevalIdentity_373 x u (.inr j) (ρ i)
    have h12 : M.toBlocks₁₂ = 0 := by
      ext i k
      simp [M, Matrix.toBlocks₁₂, mvPolynomialInProof_374, pderivEqZero_6]
    have memComplSingletonIff_2 : M.toBlocks₂₂ = Matrix.diagonal fun k => aeval x (q k) := by
      ext k k'
      simp [M, Matrix.toBlocks₂₂, mvPolynomialInProof_374, pderivEqZero_6, Derivation.leibniz, pderiv_X,
        Pi.single_apply, Matrix.diagonal_apply, eq_comm]
      split_ifs <;> simp [aevalIdentity_419]
    rw [← Matrix.fromBlocks_toBlocks M, h11Impl, h12, memComplSingletonIff_2, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_diagonal]
    exact mul_ne_zero hT.2.1 (Finset.prod_ne_zero_iff.2 fun k _ => (hu k).1)
  · rintro s (i | k)
    · exact (aevalIdentity_381 x u (v s) (v' s) (ρ i)).trans (hT.2.2.2 s i)
    · have key : ∀ l, aeval (castSuccEqLast x u) (pderiv l (mvPolynomialInProof_374 ρ p q (.inr k))) =
          aeval (castSuccEqLast x u) (pderiv l (rename algebraMapIdentity_9 (q k))) * u k +
            (if l = .inr (.inr k) then aeval x (q k) else 0) -
            aeval (castSuccEqLast x u) (pderiv l (rename algebraMapIdentity_9 (p k))) := by
        intro l
        simp only [mvPolynomialInProof_374, Sum.elim_inr, map_sub, Derivation.leibniz, pderiv_X,
          Pi.single_apply, smul_eq_mul, map_add, map_mul, apply_ite (aeval (castSuccEqLast x u)), map_zero,
          mul_ite, mul_one, mul_zero, aevalIdentity_419, aeval_X,
          eq_comm (a := (Sum.inr (Sum.inr k) : σ ⊕ (ν ⊕ κ)))]
        split_ifs <;> simp only [castSuccEqLast, Sum.elim_inr, add_zero] <;> ring
      have h := hv' s k
      simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul] at h
      simp only [key, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← mul_assoc, ← Finset.sum_mul,
        aevalIdentity_381]
      simp only [castSuccEqLast, Sum.elim_inr]
      linear_combination h

end Quotients

end Arithmetic.PointsImpl.MvPolynomialCardCondition_8
