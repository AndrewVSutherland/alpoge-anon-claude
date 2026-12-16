import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationSubmoduleAddLeAppendData

noncomputable section

namespace Arithmetic.FunctionFieldCurves.EqZeroSubSmulTheory

open Arithmetic.FunctionFieldCurves
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem constAlgEquivEq {N : GenElimCondition L t} (σ : Ω ≃ₐ[N.1] Ω) {a : Ω} (ha : a ∈ N.1) : σ a = a :=
  σ.commutes ⟨a, ha⟩

theorem sumIdentity_550 {k r : ℕ} (e : Fin r → V) (g : Fin k → Fin r → Ω) (p : Fin r → Ω) (a : Fin k → Ω) :
    ∑ j, p j • e j - ∑ i, a i • ∑ j, g i j • e j = ∑ j, (p j - ∑ i, a i * g i j) • e j := by
  simp only [Finset.smul_sum, smul_smul, sub_smul, Finset.sum_smul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

theorem univEqMax_11 {k : ℕ} (f : Fin (k + 1) → ℝ≥0) :
    Finset.univ.sup f = max (Finset.univ.sup fun i => f (Fin.castSucc i)) (f (Fin.last k)) := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (max_le ?_ (Finset.le_sup (Finset.mem_univ _)))
  · refine Fin.lastCases (le_max_right _ _) (fun i => ?_) i
    exact le_max_of_le_left (Finset.le_sup (f := fun i => f (Fin.castSucc i)) (Finset.mem_univ i))
  · exact Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _)

theorem sumEqUniv (N : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t) (μ : V → ℝ≥0) {r : ℕ} (e : Fin r → V)
    (hU : ValuationSubmoduleAddLeAppendData b.1 μ (Submodule.span Ω (Set.range e)))
    (hbest : ∀ U : Submodule Ω V, U ≤ Submodule.span Ω (Set.range e) →
      ∀ y ∈ Submodule.span Ω (Set.range e), ∃ u ∈ U, ∀ u' ∈ U, μ (y - u) ≤ μ (y - u'))
    (hli : LinearIndependent Ω e)
    (hinv : ∀ γ : Ω ≃ₐ[N.1] Ω, b.MatrixAlgCondition γ b → ∀ a : Fin r → Ω, μ (∑ i, a i • e i) = μ (∑ i, γ (a i) • e i))
    (honeImpl : ∀ n : ℕ, n ≠ 0 → b.1 (n : Ω) = 1)
    (happ : ∀ s : Finset Ω, ∃ (K : Subfield Ω) (n : ℕ) (γ : Ω ≃ₐ[N.1] Ω), 0 < n ∧ (∀ a ∈ s, a ∈ K) ∧
      b.MatrixAlgCondition γ b ∧ (∀ a ∈ K, γ a ∈ K) ∧ (∀ a ∈ K, (γ ^ n) a = a) ∧
      ∀ a ∈ K, γ a = a → ∀ ε : ℝ≥0, 0 < ε → ∃ a' ∈ N.1, b.1 (a - a') < ε) :
    ∀ k ≤ r, ∃ g : Fin k → Fin r → Ω, (∀ i j, g i j ∈ N.1) ∧ (∀ i (j : Fin r), k ≤ j.1 → g i j = 0) ∧
      (∀ i, ∑ j, g i j • e j ≠ 0) ∧
      ∀ a : Fin k → Ω, μ (∑ i, a i • ∑ j, g i j • e j) =
        Finset.univ.sup fun i => b.1 (a i) * μ (∑ j, g i j • e j) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun a => ?_⟩
    simp [hU.toFunEqZero]
  | succ k ih =>
    intro hk
    obtain ⟨g, hCoeffLeN, hg0, hgne, evalEvalInProof_15⟩ := ih (Nat.le_of_succ_le hk)
    set W := Submodule.span Ω (Set.range e)
    have heW : ∀ c : Fin r → Ω, ∑ j, c j • e j ∈ W := fun c =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    set x : Fin k → V := fun i => ∑ j, g i j • e j
    set U := Submodule.span Ω (Set.range x)
    have hUW : U ≤ W := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact heW _)
    have hUmemImpl : ∀ a : Fin k → Ω, ∑ i, a i • x i ∈ U := fun a =>
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    set kkImpl : Fin r := ⟨k, hk⟩
    set p : Fin r → Ω := Pi.single kkImpl 1
    have coprimeCard : ∀ j, p j ∈ N.1 := by
      intro j
      by_cases h : j = kkImpl
      · subst h; simp [p]
      · simp [p, h]
    have hD : ∀ a : Fin k → Ω, ∑ j, p j • e j - ∑ i, a i • x i = ∑ j, (p j - ∑ i, a i * g i j) • e j :=
      fun a => sumIdentity_550 e g p a
    obtain ⟨u, hu, hbu⟩ := hbest U hUW _ (heW p)
    obtain ⟨a0, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hu
    set d := μ (∑ j, p j • e j - ∑ i, a0 i • x i) with hd
    have hDPos : 0 < d := by
      refine pos_iff_ne_zero.mpr fun h0 => ?_
      have hz := hU.eq_zero _ (W.sub_mem (heW p) (hUW (hUmemImpl a0))) h0
      rw [hD] at hz
      have := Fintype.linearIndependent_iff.mp hli _ hz kkImpl
      simp [p, hg0 _ kkImpl le_rfl] at this
    obtain ⟨K, n, γ, hn, hsK, algebraMapInProof_147, hToSubfieldIdentity, hSumIdentity_4, hSplits⟩ := happ (Finset.univ.image a0)
    have hMemImageOfMemIdentity : ∀ i, a0 i ∈ K := fun i => hsK _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hPowEqBy_501 : ∀ m : ℕ, ∀ a ∈ K, (γ ^ m) a ∈ K := by
      intro m
      induction m with
      | zero => intro a ha; simpa using ha
      | succ m ih => intro a ha; rw [pow_succ, AlgEquiv.mul_apply]; exact ih _ (hToSubfieldIdentity a ha)
    have hPowEqBy_551 : ∀ m : ℕ, b.MatrixAlgCondition (⇑(γ ^ m)) b := by
      intro m
      induction m with
      | zero => intro a; simp
      | succ m ih => intro a; rw [pow_succ, AlgEquiv.mul_apply, ← ih (γ a)]; exact algebraMapInProof_147 a
    have hdm : ∀ m : ℕ, μ (∑ j, p j • e j - ∑ i, (γ ^ m) (a0 i) • x i) = d := by
      intro m
      rw [hd, hD, hD, hinv (γ ^ m) (hPowEqBy_551 m) (fun j => p j - ∑ i, a0 i * g i j)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [map_sub, map_sum, constAlgEquivEq _ (coprimeCard j)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, constAlgEquivEq _ (hCoeffLeN i j)]
    have hn0Impl : (n : Ω) ≠ 0 := by
      intro h
      have h1 := honeImpl n hn.ne'
      rw [h, map_zero] at h1
      exact zero_ne_one h1
    set rangeInProof_125 : Fin k → Ω := fun i => (n : Ω)⁻¹ * ∑ m ∈ Finset.range n, (γ ^ m) (a0 i)
    have hCastSucc_4 : ∀ i, rangeInProof_125 i ∈ K := fun i =>
      mul_mem (inv_mem (natCast_mem K n)) (sum_mem fun m _ => hPowEqBy_501 m _ (hMemImageOfMemIdentity i))
    have hCastSucc_3 : ∀ i, γ (rangeInProof_125 i) = rangeInProof_125 i := by
      intro i
      simp only [rangeInProof_125, map_mul, map_inv₀, map_natCast, map_sum]
      congr 1
      have h1 : ∀ m : ℕ, γ ((γ ^ m) (a0 i)) = (γ ^ (m + 1)) (a0 i) := by
        intro m; rw [pow_succ', AlgEquiv.mul_apply]
      simp_rw [h1]
      have e1 := Finset.sum_range_succ' (fun m => (γ ^ m) (a0 i)) n
      have e2 := Finset.sum_range_succ (fun m => (γ ^ m) (a0 i)) n
      simp only [pow_zero, AlgEquiv.one_apply, hSumIdentity_4 _ (hMemImageOfMemIdentity i)] at e1 e2
      linear_combination e2 - e1
    have hSumEqBy_11 : μ (∑ j, p j • e j - ∑ i, rangeInProof_125 i • x i) ≤ d := by
      have hZImpl : ∀ j, p j - ∑ i, rangeInProof_125 i * g i j =
          (n : Ω)⁻¹ * ∑ m ∈ Finset.range n, (p j - ∑ i, (γ ^ m) (a0 i) * g i j) := by
        intro j
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
          ← mul_assoc, inv_mul_cancel₀ hn0Impl, one_mul, Finset.sum_comm, Finset.mul_sum]
        simp only [rangeInProof_125, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      have hsum : ∑ j, p j • e j - ∑ i, rangeInProof_125 i • x i =
          (n : Ω)⁻¹ • ∑ m ∈ Finset.range n, (∑ j, p j • e j - ∑ i, (γ ^ m) (a0 i) • x i) := by
        simp only [hD, hZImpl, mul_smul, Finset.sum_smul, Finset.smul_sum]
        rw [Finset.sum_comm]
      rw [hsum, hU.smul _ _ (Submodule.sum_mem _ fun m _ => W.sub_mem (heW p) (hUW (hUmemImpl _))),
        map_inv₀, honeImpl n hn.ne', inv_one, one_mul]
      refine (hU.infinitePlaceLeLogHeight _ _ fun m => W.sub_mem (heW p) (hUW (hUmemImpl _))).trans (Finset.sup_le fun m _ => ?_)
      rw [hdm m]
    set C := Finset.univ.sup fun i => μ (x i)
    set ε := d / (C + 1) with hε
    have hDivPosIdentity_2 : 0 < ε := div_pos hDPos (by positivity)
    choose a' hMatrixConditionEqTop_5 castSuccInProof_8 using fun i => hSplits (rangeInProof_125 i) (hCastSucc_4 i) (hCastSucc_3 i) ε hDivPosIdentity_2
    set genIdentity : Fin r → Ω := fun j => p j - ∑ i, a' i * g i j
    have hGenIdentityIdentity_3 : ∀ j, genIdentity j ∈ N.1 := fun j =>
      sub_mem (coprimeCard j) (sum_mem fun i _ => mul_mem (hMatrixConditionEqTop_5 i) (hCoeffLeN i j))
    have hGenIdentityIdentity_2 : ∀ j : Fin r, k + 1 ≤ j.1 → genIdentity j = 0 := by
      intro j hj
      have hjk : j ≠ kkImpl := fun h => by rw [h] at hj; simp [kkImpl] at hj
      simp [genIdentity, p, hjk, fun i => hg0 i j (by omega)]
    set bddSigmaLe := ∑ j, genIdentity j • e j
    have hSumIdentity_55 : bddSigmaLe = ∑ j, p j • e j - ∑ i, a' i • x i := (hD a').symm
    have hGenIdentityIdentity : bddSigmaLe ∈ W := heW genIdentity
    have hAddEqBy_177 : ∀ u ∈ U, d ≤ μ (bddSigmaLe + u) := by
      intro u hu
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hu
      have h1 := hbu (∑ i, (a' i - c i) • x i) (hUmemImpl _)
      have h2 : ∑ j, p j • e j - ∑ i, (a' i - c i) • x i = bddSigmaLe + ∑ i, c i • x i := by
        rw [hSumIdentity_55]; simp only [sub_smul, Finset.sum_sub_distrib]; abel
      rw [h2] at h1
      exact h1
    have hByIdentity_645 : μ bddSigmaLe ≤ d := by
      have h1 : bddSigmaLe = (∑ j, p j • e j - ∑ i, rangeInProof_125 i • x i) + ∑ i, (rangeInProof_125 i - a' i) • x i := by
        rw [hSumIdentity_55]; simp only [sub_smul, Finset.sum_sub_distrib]; abel
      rw [h1]
      refine (hU.add_le _ (W.sub_mem (heW p) (hUW (hUmemImpl _))) _ (hUW (hUmemImpl _))).trans (max_le hSumEqBy_11 ?_)
      rw [evalEvalInProof_15]
      refine Finset.sup_le fun i _ => ?_
      calc b.1 (rangeInProof_125 i - a' i) * μ (∑ j, g i j • e j) ≤ ε * C :=
            mul_le_mul' (castSuccInProof_8 i).le (Finset.le_sup (f := fun i => μ (x i)) (Finset.mem_univ i))
        _ ≤ d := by
          rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          exact mul_le_mul_right le_self_add d
    have hAddIdentity_234 : ∀ u ∈ U, μ bddSigmaLe ≤ μ (bddSigmaLe + u) := fun u hu => hByIdentity_645.trans (hAddEqBy_177 u hu)
    have hCastSucc_5 : bddSigmaLe ≠ 0 := by
      intro h0
      have h1 := hAddEqBy_177 0 U.zero_mem
      rw [h0, add_zero, hU.toFunEqZero] at h1
      exact (not_le.mpr hDPos) h1
    refine ⟨Fin.snoc g genIdentity, ?_, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hGenIdentityIdentity_3 j
      · simpa using hCoeffLeN i j
    · intro i j hj
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hGenIdentityIdentity_2 j hj
      · simpa using hg0 i j (by omega)
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hCastSucc_5
      · simpa using hgne i
    · intro a
      rw [Fin.sum_univ_castSucc, univEqMax_11]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [← evalEvalInProof_15 fun i => a (Fin.castSucc i)]
      set c := a (Fin.last k)
      change μ (∑ i, a (Fin.castSucc i) • x i + c • bddSigmaLe) = max (μ (∑ i, a (Fin.castSucc i) • x i)) (b.1 c * μ bddSigmaLe)
      by_cases hc0 : c = 0
      · rw [hc0, zero_smul, add_zero, map_zero, zero_mul, max_eq_left (by positivity)]
      have hcs : c • ∑ i, (c⁻¹ * a (Fin.castSucc i)) • x i = ∑ i, a (Fin.castSucc i) • x i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      have hrw : ∑ i, a (Fin.castSucc i) • x i + c • bddSigmaLe =
          c • (bddSigmaLe + ∑ i, (c⁻¹ * a (Fin.castSucc i)) • x i) := by
        rw [smul_add, hcs, add_comm]
      have hback : b.1 c * μ (∑ i, (c⁻¹ * a (Fin.castSucc i)) • x i) = μ (∑ i, a (Fin.castSucc i) • x i) := by
        rw [← hU.smul c _ (hUW (hUmemImpl _)), hcs]
      rw [hrw, hU.smul c _ (W.add_mem hGenIdentityIdentity (hUW (hUmemImpl _))), hU.addEqMax_2 hUW hGenIdentityIdentity hAddIdentity_234 (hUmemImpl _),
        mul_max_of_nonneg _ _ (by positivity), hback, max_comm]

end Arithmetic.FunctionFieldCurves.EqZeroSubSmulTheory
