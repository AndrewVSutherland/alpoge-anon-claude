import P.EffectiveVojtaInequality.TangentFormHeights.OrderOneCentersIsolated

noncomputable section

namespace Arithmetic.TangentFormHeights

open MvPolynomial

variable {ν F : Type} [Field F]

private def SupportFinsuppCondition_4 (n : ℕ) (p : MvPolynomial ν F) : Prop :=
  ∀ d ∈ p.support, n ≤ Finsupp.degree d

private lemma mvPolynomialInProof_768 (n : ℕ) : SupportFinsuppCondition_4 n (0 : MvPolynomial ν F) := by
  intro d hd
  simp at hd

private lemma SupportFinsuppCondition_4.mono {m n : ℕ} {p : MvPolynomial ν F} (h : SupportFinsuppCondition_4 n p) (hmn : m ≤ n) :
    SupportFinsuppCondition_4 m p :=
  fun d hd => hmn.trans (h d hd)

private lemma SupportFinsuppCondition_4.add [DecidableEq ν] {n : ℕ} {p q : MvPolynomial ν F} (hp : SupportFinsuppCondition_4 n p)
    (hq : SupportFinsuppCondition_4 n q) : SupportFinsuppCondition_4 n (p + q) := by
  intro d hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  exacts [hp d h, hq d h]

private lemma SupportFinsuppCondition_4.existsCharZeroIsAlgClosed {n : ℕ} {p : MvPolynomial ν F} (hp : SupportFinsuppCondition_4 n p) :
    SupportFinsuppCondition_4 n (-p) := by
  intro d hd
  rw [support_neg] at hd
  exact hp d hd

private lemma SupportFinsuppCondition_4.mprInProof [DecidableEq ν] {ι : Type} (s : Finset ι) (p : ι → MvPolynomial ν F) (n : ℕ)
    (h : ∀ i ∈ s, SupportFinsuppCondition_4 n (p i)) : SupportFinsuppCondition_4 n (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolynomialInProof_768 n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

private lemma SupportFinsuppCondition_4.mul [DecidableEq ν] {m n : ℕ} {p q : MvPolynomial ν F} (hp : SupportFinsuppCondition_4 m p)
    (hq : SupportFinsuppCondition_4 n q) : SupportFinsuppCondition_4 (m + n) (p * q) := by
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul p q hd)
  rw [map_add]
  exact Nat.add_le_add (hp a ha) (hq b hb)

private lemma finsuppEqN {n : ℕ} {p : MvPolynomial ν F} (h : p.IsHomogeneous n)
    {d : ν →₀ ℕ} (hd : p.coeff d ≠ 0) : Finsupp.degree d = n := by
  rw [Finsupp.degree_eq_weight_one]
  exact h hd

private lemma memSupportIff_2 {n : ℕ} {p : MvPolynomial ν F} (h : p.IsHomogeneous n) :
    SupportFinsuppCondition_4 n p :=
  fun _ hd => (finsuppEqN h (mem_support_iff.1 hd)).ge

private lemma pEqZero_37 {n : ℕ} {p : MvPolynomial ν F} (h : p.IsHomogeneous n)
    (ho : SupportFinsuppCondition_4 (n + 1) p) : p = 0 := by
  refine MvPolynomial.ext _ _ fun d => ?_
  by_contra hd'
  have hd : p.coeff d ≠ 0 := by simpa using hd'
  have h1 := finsuppEqN h hd
  have h2 := ho d (mem_support_iff.2 hd)
  omega

private def IsHomogeneousCondition_10 (n : ℕ) (p p₀ : MvPolynomial ν F) : Prop :=
  p₀.IsHomogeneous n ∧ SupportFinsuppCondition_4 (n + 1) (p - p₀)

private lemma IsHomogeneousCondition_10.monoLeSucc_3 [DecidableEq ν] {n : ℕ} {p p₀ : MvPolynomial ν F} (h : IsHomogeneousCondition_10 n p p₀) :
    SupportFinsuppCondition_4 n p := by
  simpa using (memSupportIff_2 h.1).add (h.2.mono n.le_succ)

private lemma IsHomogeneousCondition_10.mul [DecidableEq ν] {m n : ℕ} {p p₀ q q₀ : MvPolynomial ν F} (hp : IsHomogeneousCondition_10 m p p₀)
    (hq : IsHomogeneousCondition_10 n q q₀) : IsHomogeneousCondition_10 (m + n) (p * q) (p₀ * q₀) := by
  refine ⟨hp.1.mul hq.1, ?_⟩
  have e : p * q - p₀ * q₀ = (p - p₀) * q + p₀ * (q - q₀) := by ring
  rw [e]
  refine SupportFinsuppCondition_4.add ?_ ?_
  · have h := hp.2.mul hq.monoLeSucc_3
    rwa [show m + 1 + n = m + n + 1 by omega] at h
  · exact (memSupportIff_2 hp.1).mul hq.2

private lemma mvPolynomialInProof_871 [DecidableEq ν] : IsHomogeneousCondition_10 0 (1 : MvPolynomial ν F) 1 :=
  ⟨isHomogeneous_one ν F, by simpa using mvPolynomialInProof_768 1⟩

private lemma IsHomogeneousCondition_10.pow [DecidableEq ν] {n : ℕ} {p p₀ : MvPolynomial ν F} (h : IsHomogeneousCondition_10 n p p₀) (e : ℕ) :
    IsHomogeneousCondition_10 (e * n) (p ^ e) (p₀ ^ e) := by
  induction e with
  | zero => simpa using mvPolynomialInProof_871
  | succ e ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul h

private lemma sumMemProd_16 [DecidableEq ν] {ι : Type} (s : Finset ι) (p p₀ : ι → MvPolynomial ν F) (n : ι → ℕ)
    (h : ∀ i ∈ s, IsHomogeneousCondition_10 (n i) (p i) (p₀ i)) :
    IsHomogeneousCondition_10 (∑ i ∈ s, n i) (∏ i ∈ s, p i) (∏ i ∈ s, p₀ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolynomialInProof_871
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))

private lemma oneLeIffNeZeroFinsupp {p : MvPolynomial ν F} (h : eval 0 p = 0) :
    SupportFinsuppCondition_4 1 p := by
  intro d hd
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rw [Finsupp.degree_eq_zero_iff] at h0
  subst h0
  rw [eval_zero, constantCoeff_eq] at h
  exact mem_support_iff.1 hd h

private lemma polynomialAeval_17 [DecidableEq ν] (g : MvPolynomial ν F) (c : Polynomial F) :
    IsHomogeneousCondition_10 0 (Polynomial.aeval g c) (C (c.eval (eval 0 g))) := by
  refine ⟨isHomogeneous_C _ _, oneLeIffNeZeroFinsupp ?_⟩
  have e : eval 0 (Polynomial.aeval g c) = c.eval (eval 0 g) := by
    have e' : aeval (0 : ν → F) (Polynomial.aeval g c) = Polynomial.aeval (aeval (0 : ν → F) g) c :=
      (Polynomial.aeval_algHom_apply _ _ _).symm
    simpa [coe_aeval_eq_eval, Polynomial.coe_aeval_eq_eval] using e'
  rw [map_sub, eval_C, e, sub_self]

private def matrixInProof_432 [Fintype ν] (p : MvPolynomial ν F) : MvPolynomial ν F :=
  ∑ j, C (p.coeff (Finsupp.single j 1)) * X j

private lemma matrixInProof_896 [Fintype ν] [DecidableEq ν] {p : MvPolynomial ν F} (h : eval 0 p = 0) :
    IsHomogeneousCondition_10 1 p (matrixInProof_432 p) := by
  refine ⟨IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _, ?_⟩
  intro d hd
  by_contra hlt
  apply mem_support_iff.1 hd
  rw [coeff_sub, matrixInProof_432, coeff_sum]
  simp only [coeff_C_mul, coeff_X]
  rcases (show Finsupp.degree d = 0 ∨ Finsupp.degree d = 1 by omega) with h0 | h1
  · rw [Finsupp.degree_eq_zero_iff] at h0
    subst h0
    rw [eval_zero, constantCoeff_eq] at h
    simp [h]
  · obtain ⟨j, rfl⟩ : d ∈ Set.range fun a => Finsupp.single a 1 := by
      rw [Finsupp.range_single_one]
      exact h1
    simp [Finsupp.single_left_inj one_ne_zero]

private lemma evalEqCoeff_24 [DecidableEq ν] (j : ν) (p : MvPolynomial ν F) :
    eval 0 (pderiv j p) = p.coeff (Finsupp.single j 1) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [pderiv_monomial, eval_zero, constantCoeff_monomial, coeff_monomial]
    by_cases hs : s = Finsupp.single j 1
    · subst hs
      simp
    · simp only [hs, ↓reduceIte]
      split_ifs with h0
      · have hle : s ≤ Finsupp.single j 1 := tsub_eq_zero_iff_le.1 h0
        have hsj : s j = 0 := by
          by_contra hsj
          apply hs
          ext i
          have hi := hle i
          by_cases hij : i = j
          · subst hij
            simp only [Finsupp.single_eq_same] at hi ⊢
            omega
          · simp only [Finsupp.single_eq_of_ne hij] at hi ⊢
            omega
        simp [hsj]
      · rfl
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    simp

private lemma injectiveAeval_6 [Fintype ν] [DecidableEq ν] (f : ν → MvPolynomial ν F)
    (hJImpl : (Matrix.of fun i j => (f i).coeff (Finsupp.single j 1)).det ≠ 0) :
    Function.Injective (aeval (R := F) fun i => matrixInProof_432 (f i)) := by
  set J := Matrix.of fun i j => (f i).coeff (Finsupp.single j 1)
  have hJK : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hJImpl)
  let back : MvPolynomial ν F →ₐ[F] MvPolynomial ν F := aeval (R := F) fun i => ∑ j, C (J⁻¹ i j) * X j
  have key : ∀ i, back (matrixInProof_432 (f i)) = X i := by
    intro i
    simp only [back, matrixInProof_432, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    simp_rw [Finset.mul_sum, ← mul_assoc, ← C_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum]
    have h1 : ∀ m, ∑ j, (f i).coeff (Finsupp.single j 1) * J⁻¹ j m = (1 : Matrix ν ν F) i m := by
      intro m
      rw [← hJK, Matrix.mul_apply]
      rfl
    simp_rw [h1, Matrix.one_apply]
    simp
  have hcomp : back.comp (aeval (R := F) fun i => matrixInProof_432 (f i)) = AlgHom.id F _ := by
    apply algHom_ext
    intro i
    simp [key]
  exact Function.LeftInverse.injective (g := back) fun p => by
    simpa using DFunLike.congr_fun hcomp p

private lemma coeffDistinct_10 [Fintype ν] [DecidableEq ν] (f : ν → MvPolynomial ν F)
    (g : MvPolynomial ν F) (P : MvPolynomial ν (Polynomial F)) (hP : P ≠ 0) (hf : ∀ i, eval 0 (f i) = 0)
    (hJImpl : (Matrix.of fun i j => (f i).coeff (Finsupp.single j 1)).det ≠ 0)
    (hR : eval₂ (Polynomial.aeval g).toRingHom f P = 0) :
    ∃ α, P.coeff α ≠ 0 ∧ (P.coeff α).eval (eval 0 g) = 0 := by
  obtain ⟨α₀, hα₀, hminImpl⟩ := P.support.exists_min_image (fun α => Finsupp.degree α) (support_nonempty.2 hP)
  by_contra hNeInProof
  push Not at hNeInProof
  set k := Finsupp.degree α₀ with hk
  have htermImpl : ∀ α ∈ P.support, IsHomogeneousCondition_10 (Finsupp.degree α)
      (Polynomial.aeval g (P.coeff α) * ∏ i ∈ α.support, f i ^ α i)
      (C ((P.coeff α).eval (eval 0 g)) * ∏ i ∈ α.support, matrixInProof_432 (f i) ^ α i) := by
    intro α _
    have h := (polynomialAeval_17 g (P.coeff α)).mul (sumMemProd_16 α.support (fun i => f i ^ α i)
      (fun i => matrixInProof_432 (f i) ^ α i) (fun i => α i * 1) fun i _ => (matrixInProof_896 (hf i)).pow (α i))
    have hdegImpl : Finsupp.degree α = ∑ i ∈ α.support, α i := rfl
    simp only [mul_one, zero_add] at h
    rw [hdegImpl]
    exact h
  set S := ∑ α ∈ P.support, if Finsupp.degree α = k then
    C ((P.coeff α).eval (eval 0 g)) * ∏ i ∈ α.support, matrixInProof_432 (f i) ^ α i else 0 with hSdef
  have hIsHomogeneousIdentity_7 : S.IsHomogeneous k := IsHomogeneous.sum _ _ _ fun α hα => by
    split_ifs with h
    · exact h ▸ (htermImpl α hα).1
    · exact isHomogeneous_zero _ _ _
  have hAddEqBy_193 : SupportFinsuppCondition_4 (k + 1) (0 - S) := by
    rw [← hR, eval₂_eq, ← Finset.sum_sub_distrib]
    refine SupportFinsuppCondition_4.mprInProof _ _ _ fun α hα => ?_
    split_ifs with h
    · have h2 := (htermImpl α hα).2
      rw [h] at h2
      simpa using h2
    · rw [sub_zero]
      exact (htermImpl α hα).monoLeSucc_3.mono (by have := hminImpl α hα; omega)
  have hS : S = 0 := pEqZero_37 hIsHomogeneousIdentity_7 (by simpa using hAddEqBy_193.existsCharZeroIsAlgClosed)
  set Q : MvPolynomial ν F := ∑ α ∈ P.support, if Finsupp.degree α = k then
    monomial α ((P.coeff α).eval (eval 0 g)) else 0 with hQEqAdd
  have hQ : aeval (fun i => matrixInProof_432 (f i)) Q = S := by
    rw [hQEqAdd, hSdef, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    · simp
  have hAevalGtElim : Q = 0 := injectiveAeval_6 f hJImpl (by rw [hQ, hS, map_zero])
  have hcoeff : Q.coeff α₀ = (P.coeff α₀).eval (eval 0 g) := by
    rw [hQEqAdd, coeff_sum, Finset.sum_eq_single α₀]
    · simp [hk]
    · intro β _ hβ
      split_ifs <;> simp [coeff_monomial, hβ]
    · intro h
      exact absurd hα₀ h
  exact hNeInProof α₀ (mem_support_iff.1 hα₀) (by rw [← hcoeff, hAevalGtElim]; simp)

private def shift (x : ν → F) : MvPolynomial ν F →ₐ[F] MvPolynomial ν F :=
  aeval fun i => X i + C (x i)

private lemma shiftEqWittVector (x : ν → F) (i : ν) : shift x (X i) = X i + C (x i) :=
  aeval_X _ _

private lemma evalIdentity_409 (x : ν → F) (p : MvPolynomial ν F) : eval 0 (shift x p) = eval x p := by
  have h : (eval 0).comp (shift x).toRingHom = eval x := by
    apply ringHom_ext
    · intro r
      simp [shift]
    · intro i
      simp [shiftEqWittVector]
  exact DFunLike.congr_fun h p

private lemma pderivEqShift [DecidableEq ν] (x : ν → F) (j : ν) (p : MvPolynomial ν F) :
    pderiv j (shift x p) = shift x (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [shift]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, pderiv_mul, pderiv_mul, hp, shiftEqWittVector]
    simp only [map_add, map_mul, shiftEqWittVector, pderiv_C, add_zero, pderiv_X]
    by_cases hij : j = i
    · subst hij
      simp
    · simp [Ne.symm hij]

private lemma shiftEqEval_3 (x : ν → F) (f : ν → MvPolynomial ν F) (g : MvPolynomial ν F)
    (P : MvPolynomial ν (Polynomial F)) :
    shift x (eval₂ (Polynomial.aeval g).toRingHom f P) =
      eval₂ (Polynomial.aeval (shift x g)).toRingHom (fun i => shift x (f i)) P := by
  have h : (shift x : MvPolynomial ν F →+* MvPolynomial ν F).comp (Polynomial.aeval g).toRingHom =
      (Polynomial.aeval (shift x g)).toRingHom :=
    RingHom.ext fun c => (Polynomial.aeval_algHom_apply (shift x) g c).symm
  rw [← AlgHom.coe_toRingHom (shift x), hom_eval₂, h]
  rfl

theorem hnormOptionEquivLeft : MvPolynomialPolynomialCondition_5 := by
  intro ν F _ _ _ f g x P hP hf hJImpl hR
  have hJ' : (Matrix.of fun i j => (shift x (f i)).coeff (Finsupp.single j 1)).det ≠ 0 := by
    simp_rw [← evalEqCoeff_24, pderivEqShift, evalIdentity_409]
    exact hJImpl
  obtain ⟨α, hα, h⟩ := coeffDistinct_10 (fun i => shift x (f i)) (shift x g) P hP
    (fun i => by rw [evalIdentity_409, hf]) hJ' (by rw [← shiftEqEval_3, hR, map_zero])
  exact ⟨α, hα, by rwa [evalIdentity_409] at h⟩

end Arithmetic.TangentFormHeights
