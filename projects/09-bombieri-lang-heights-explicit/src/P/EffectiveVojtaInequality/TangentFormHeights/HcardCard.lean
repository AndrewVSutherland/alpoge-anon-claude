import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticOrderOneCentersIsolated

noncomputable section
namespace Arithmetic.TangentFormHeights.OrderOneCentersIsolated
open MvPolynomial

private def finsuppEquivFunOnFinite_9 {r D : ℕ} (α : Fin r → Fin (D + 1)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)

private lemma injectiveInProof_198 {r D : ℕ} : Function.Injective (finsuppEquivFunOnFinite_9 (r := r) (D := D)) := by
  intro α β h
  funext i
  apply Fin.ext
  have := DFunLike.congr_fun h i
  simpa [finsuppEquivFunOnFinite_9] using this

private def mvPolynomialPolynomial_26 {F : Type} [Field F] {r D : ℕ} (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) :
    MvPolynomial (Fin r) (Polynomial F) :=
  ∑ c, monomial (finsuppEquivFunOnFinite_9 c.1) (Polynomial.monomial (c.2 : ℕ) (u c))

private lemma coeffEqSum_5 {F : Type} [Field F] {r D : ℕ}
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) (α : Fin r →₀ ℕ) (k : ℕ) :
    ((mvPolynomialPolynomial_26 u).coeff α).coeff k = ∑ c, if finsuppEquivFunOnFinite_9 c.1 = α ∧ (c.2 : ℕ) = k then u c else 0 := by
  unfold mvPolynomialPolynomial_26
  rw [coeff_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [coeff_monomial]
  split_ifs with h1 h2 h2 <;> simp_all [Polynomial.coeff_monomial]

private lemma sumIdentity_845 {ι M : Type} [Fintype ι] [AddCommMonoid M] (p : ι → Prop) [DecidablePred p]
    (u : ι → M) (h : ∀ a b, p a → p b → a = b) :
    (∑ c, if p c then u c else 0) = 0 ∨ ∃ c, (∑ c, if p c then u c else 0) = u c := by
  by_cases hc : ∃ c, p c
  · obtain ⟨c, hc⟩ := hc
    refine Or.inr ⟨c, ?_⟩
    rw [Finset.sum_eq_single c (fun b _ hb => ite_eq_right fun hp => hb (h b c hp hc)) (by simp), ite_eq_left hc]
  · exact Or.inl (Finset.sum_eq_zero fun c _ => ite_eq_right fun hp => hc ⟨c, hp⟩)

private lemma aEqB_103 {r D : ℕ} (α : Fin r →₀ ℕ) (k : ℕ) (a b : (Fin r → Fin (D + 1)) × Fin (D + 1)) :
    (finsuppEquivFunOnFinite_9 a.1 = α ∧ (a.2 : ℕ) = k) → (finsuppEquivFunOnFinite_9 b.1 = α ∧ (b.2 : ℕ) = k) → a = b := by
  rintro ⟨h1, h2⟩ ⟨h3, h4⟩
  exact Prod.ext (injectiveInProof_198 (h1.trans h3.symm)) (Fin.ext (h2.trans h4.symm))

private lemma coeffIdentity_346 {F : Type} [Field F] {r D : ℕ}
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) (α : Fin r →₀ ℕ) (k : ℕ) :
    ((mvPolynomialPolynomial_26 u).coeff α).coeff k = 0 ∨ ∃ c, ((mvPolynomialPolynomial_26 u).coeff α).coeff k = u c := by
  rw [coeffEqSum_5]
  exact sumIdentity_845 _ u (aEqB_103 α k)

private lemma valueNeZero_592 {F : Type} [Field F] {r D : ℕ}
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) (hu : u ≠ 0) : mvPolynomialPolynomial_26 u ≠ 0 := by
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hu
  intro h0
  apply hc
  have h := coeffEqSum_5 u (finsuppEquivFunOnFinite_9 c.1) c.2
  rw [Finset.sum_eq_single c (fun b _ hb => ite_eq_right fun hp => hb (aEqB_103 _ _ b c hp ⟨rfl, rfl⟩))
    (by simp), ite_eq_left ⟨rfl, rfl⟩, h0] at h
  simpa using h.symm

private def mvPolynomialInProof_283 {F : Type} [Field F] {r D : ℕ} (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r)
    (c : (Fin r → Fin (D + 1)) × Fin (D + 1)) : MvPolynomial (Fin r) F :=
  (∏ i, f i ^ (c.1 i : ℕ)) * X j ^ (c.2 : ℕ)

private lemma evalEqMvPolynomial_21 {F : Type} [Field F] {r D : ℕ} (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r)
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) :
    eval₂ (Polynomial.aeval (X j)).toRingHom f (mvPolynomialPolynomial_26 u) = ∑ c, C (u c) * mvPolynomialInProof_283 f j c := by
  unfold mvPolynomialPolynomial_26 mvPolynomialInProof_283
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [finsuppEquivFunOnFinite_9, Polynomial.aeval_monomial, algebraMap_eq]
  ring

private lemma mvPolynomialBound_42 {F : Type} [Field F] {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (hn : 1 ≤ n) (hdegImpl : ∀ i, (f i).totalDegree ≤ n)
    (c : (Fin r → Fin (arithmeticOrderOneCentersIsolated r n + 1)) × Fin (arithmeticOrderOneCentersIsolated r n + 1)) :
    (mvPolynomialInProof_283 f j c).totalDegree ≤ natDegreeSupport r n := by
  unfold mvPolynomialInProof_283 natDegreeSupport
  have hc2Impl : (c.2 : ℕ) ≤ arithmeticOrderOneCentersIsolated r n := Nat.lt_succ_iff.mp c.2.isLt
  have hprodImpl : (∏ i, f i ^ (c.1 i : ℕ)).totalDegree ≤ r * (arithmeticOrderOneCentersIsolated r n * n) := by
    refine (totalDegree_finsetProd _ _).trans ?_
    have : ∀ i ∈ (Finset.univ : Finset (Fin r)), (f i ^ (c.1 i : ℕ)).totalDegree ≤ arithmeticOrderOneCentersIsolated r n * n := by
      intro i _
      exact (totalDegree_pow _ _).trans
        (Nat.mul_le_mul (Nat.lt_succ_iff.mp (c.1 i).isLt) (hdegImpl i))
    simpa using Finset.sum_le_sum this
  have hX : (X j ^ (c.2 : ℕ) : MvPolynomial (Fin r) F).totalDegree ≤ arithmeticOrderOneCentersIsolated r n := by
    rw [totalDegree_X_pow]; exact hc2Impl
  have hD : arithmeticOrderOneCentersIsolated r n ≤ n * arithmeticOrderOneCentersIsolated r n := Nat.le_mul_of_pos_left _ hn
  refine (totalDegree_mul _ _).trans ?_
  calc _ ≤ r * (arithmeticOrderOneCentersIsolated r n * n) + n * arithmeticOrderOneCentersIsolated r n := Nat.add_le_add hprodImpl (hX.trans hD)
    _ = (r + 1) * n * arithmeticOrderOneCentersIsolated r n := by ring

private lemma mvPolynomialEqZero_75 {F : Type} [Field F] {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (hn : 1 ≤ n) (hdegImpl : ∀ i, (f i).totalDegree ≤ n)
    (c : (Fin r → Fin (arithmeticOrderOneCentersIsolated r n + 1)) × Fin (arithmeticOrderOneCentersIsolated r n + 1)) (γ : Fin r →₀ ℕ) (i : Fin r)
    (hi : natDegreeSupport r n < γ i) : (mvPolynomialInProof_283 f j c).coeff γ = 0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  have hmem : i ∈ γ.support := Finsupp.mem_support_iff.mpr (by omega)
  exact (mvPolynomialBound_42 f j hn hdegImpl c).trans_lt
    (hi.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem))

private lemma mvPolynomialEqZero_86 {F : Type} [Field F] {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (hn : 1 ≤ n) (hdegImpl : ∀ i, (f i).totalDegree ≤ n)
    (u : (Fin r → Fin (arithmeticOrderOneCentersIsolated r n + 1)) × Fin (arithmeticOrderOneCentersIsolated r n + 1) → F)
    (boundedDegree_139 : (matrixInProof_351 f j (arithmeticOrderOneCentersIsolated r n) (natDegreeSupport r n)).mulVec u = 0) :
    ∑ c, C (u c) * mvPolynomialInProof_283 f j c = 0 := by
  ext γ
  simp only [coeff_sum, coeff_C_mul]
  suffices hs : ∑ c, u c * (mvPolynomialInProof_283 f j c).coeff γ = 0 by rw [hs]; simp
  by_cases prodMulDistribHprod : ∀ i, γ i ≤ natDegreeSupport r n
  · let γ' : Fin r → Fin (natDegreeSupport r n + 1) := fun i => ⟨γ i, Nat.lt_succ_of_le (prodMulDistribHprod i)⟩
    have hγ : Finsupp.equivFunOnFinite.symm (fun i => (γ' i : ℕ)) = γ := by
      ext i; simp [γ']
    have h := congrFun boundedDegree_139 γ'
    simp only [Matrix.mulVec, dotProduct, matrixInProof_351, Matrix.of_apply, Pi.zero_apply, hγ] at h
    rw [← h]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_comm]; rfl
  · push Not at prodMulDistribHprod
    obtain ⟨i, hi⟩ := prodMulDistribHprod
    exact Finset.sum_eq_zero fun c _ => by rw [mvPolynomialEqZero_75 f j hn hdegImpl c γ i hi, mul_zero]

theorem hcardCard_8 : CardConditionCondition_34 := by
  intro hPCImpl hKM locInProof_62 F _ r n f a j hn hdegImpl logHeightLeFinrank hjacImpl
  have hcard : Fintype.card (Fin r → Fin (natDegreeSupport r n + 1)) = inlInr_15 r n := by
    simp [inlInr_15]
  obtain ⟨m, u, hm, hu, boundedDegree_139, hminImpl⟩ := hKM _ _ F (matrixInProof_351 f j (arithmeticOrderOneCentersIsolated r n) (natDegreeSupport r n)) (hPCImpl r n hn)
  have hP : eval₂ (Polynomial.aeval (X j)).toRingHom f (mvPolynomialPolynomial_26 u) = 0 := by
    rw [evalEqMvPolynomial_21]; exact mvPolynomialEqZero_86 f j hn hdegImpl u boundedDegree_139
  obtain ⟨α, hα, oneLeExpExp⟩ := locInProof_62 (Fin r) F f (X j) a (mvPolynomialPolynomial_26 u) (valueNeZero_592 u hu) logHeightLeFinrank hjacImpl hP
  refine ⟨(mvPolynomialPolynomial_26 u).coeff α, hα, by simpa using oneLeExpExp, fun k => ?_⟩
  rcases coeffIdentity_346 u α k with h | ⟨c, hc⟩
  · exact Or.inl h
  · rw [hc]
    rcases hminImpl c with h | ⟨mvPolynomialIffEval, detNeZero_2, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨m, mvPolynomialIffEval, detNeZero_2, hcard ▸ hm, h⟩

end Arithmetic.TangentFormHeights.OrderOneCentersIsolated
