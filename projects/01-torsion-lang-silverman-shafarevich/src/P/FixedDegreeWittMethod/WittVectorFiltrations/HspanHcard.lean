import P.FixedDegreeWittMethod.WittVectorFiltrations.ArithmeticFixedDegreeCondition3

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector maximalIdealIdentity)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

namespace ArithmeticFixedDegreeCondition_39

section Graded
variable {A ι : Type} [CommRing A] {Φ : ℕ → AddSubgroup A}

private def CoeffCondition_24 (Φ : ℕ → AddSubgroup A) (e : ℕ) (q : MvPolynomial ι A) : Prop :=
  ∀ a, q.coeff a ∈ Φ e

private theorem coeffCondition_24 (hmono : Monotone Φ) {e e' : ℕ} (h : e ≤ e')
    {q : MvPolynomial ι A} (hq : CoeffCondition_24 Φ e q) : CoeffCondition_24 Φ e' q :=
  fun a => hmono h (hq a)

private theorem coeffConditionMvPolynomial_4 {e : ℕ} {r : A} (hr : r ∈ Φ e) :
    CoeffCondition_24 Φ e (C r : MvPolynomial ι A) := by
  intro a
  classical
  rw [coeff_C]
  split_ifs
  · exact hr
  · exact zero_mem _

private theorem coeffConditionMvPolynomial_3 (hmono : Monotone Φ) (honeImpl : (1 : A) ∈ Φ 0) (e : ℕ)
    (l : ι) : CoeffCondition_24 Φ e (X l : MvPolynomial ι A) := by
  classical
  intro a
  rw [coeff_X]
  split_ifs
  · exact hmono (Nat.zero_le e) honeImpl
  · exact zero_mem _

private theorem coeffCondition_40 {e : ℕ} {q r : MvPolynomial ι A} (hq : CoeffCondition_24 Φ e q)
    (hr : CoeffCondition_24 Φ e r) : CoeffCondition_24 Φ e (q + r) :=
  fun a => by simpa using add_mem (hq a) (hr a)

private theorem coeffCondition_50 {e : ℕ} {q r : MvPolynomial ι A} (hq : CoeffCondition_24 Φ e q)
    (hr : CoeffCondition_24 Φ e r) : CoeffCondition_24 Φ e (q - r) :=
  fun a => by rw [coeff_sub]; exact sub_mem (hq a) (hr a)

private theorem coeffConditionMembership {e : ℕ} {β : Type} (s : Finset β) (f : β → MvPolynomial ι A)
    (h : ∀ b ∈ s, CoeffCondition_24 Φ e (f b)) : CoeffCondition_24 Φ e (∑ b ∈ s, f b) :=
  fun a => by rw [coeff_sum]; exact sum_mem fun b hb => h b hb a

private theorem coeffCondition_30 (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {e e' : ℕ} {q r : MvPolynomial ι A} (hq : CoeffCondition_24 Φ e q) (hr : CoeffCondition_24 Φ e' r) :
    CoeffCondition_24 Φ (e + e') (q * r) := by
  classical
  intro a
  rw [coeff_mul]
  exact sum_mem fun u _ => hmul _ _ _ _ (hq _) (hr _)

private theorem coeffConditionMvPolynomial_7 (honeImpl : (1 : A) ∈ Φ 0) : CoeffCondition_24 Φ 0 (1 : MvPolynomial ι A) := by
  rw [← C_1]
  exact coeffConditionMvPolynomial_4 honeImpl

private theorem coeffCondition_48 (honeImpl : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) {e : ℕ}
    {q : MvPolynomial ι A} (hq : CoeffCondition_24 Φ e q) (n : ℕ) : CoeffCondition_24 Φ (n * e) (q ^ n) := by
  induction n with
  | zero => simpa using coeffConditionMvPolynomial_7 honeImpl
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact coeffCondition_30 hmul ih hq

private theorem coeffConditionMemProd (honeImpl : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {β : Type}
    (s : Finset β) (f : β → MvPolynomial ι A) (d : β → ℕ)
    (h : ∀ b ∈ s, CoeffCondition_24 Φ (d b) (f b)) :
    CoeffCondition_24 Φ (∑ b ∈ s, d b) (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffConditionMvPolynomial_7 honeImpl
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact coeffCondition_30 hmul (h b (Finset.mem_insert_self b s))
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

private theorem prodMemSum_15 (honeImpl : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {β : Type}
    (s : Finset β) (f : β → A) (d : β → ℕ) (h : ∀ b ∈ s, f b ∈ Φ (d b)) :
    ∏ b ∈ s, f b ∈ Φ (∑ b ∈ s, d b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using honeImpl
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact hmul _ _ _ _ (h b (Finset.mem_insert_self b s))
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

private theorem univMembership (honeImpl : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι A) {e : ℕ} (h : ∀ i j, N i j ∈ Φ e) : N.det ∈ Φ (card ι * e) := by
  rw [Matrix.det_apply]
  refine sum_mem fun τ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  have := prodMemSum_15 honeImpl hmul Finset.univ (fun i => N (τ i) i) (fun _ => e) fun i _ => h _ _
  simpa [Finset.sum_const, Finset.card_univ] using this

private theorem kernelMemDim (hmono : Monotone Φ) (honeImpl : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι A) {e : ℕ} (h : ∀ i j, N i j ∈ Φ e) (i j : ι) :
    N.adjugate i j ∈ Φ (card ι * e) := by
  rw [Matrix.adjugate_apply]
  refine univMembership honeImpl hmul _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact hmono (Nat.zero_le e) honeImpl
    · exact zero_mem _
  · exact h a b

end Graded

section Expansion
variable {A ι : Type} [CommRing A] (x : ι → A)

private theorem coeffIdentity_138 (P : MvPolynomial ι A) (a : A) (n : ι) (m : ι →₀ ℕ) :
    (P * (C a + X n)).coeff m = P.coeff m * a + (P * X n).coeff m := by
  have h1 : (P * C a).coeff m = P.coeff m * a := by rw [mul_comm, coeff_C_mul, mul_comm]
  rw [mul_add]
  simp [h1]

private theorem aevalEqEval_32 (F : MvPolynomial ι A) :
    (aeval (fun l => C (x l) + X l) F).coeff 0 = eval x F := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, ← hf, ← hg]; simp
  | mul_X f n hf =>
    rw [map_mul, aeval_X, coeffIdentity_138, hf, coeff_mul_X']
    simp [mul_comm]

private theorem aevalEqEval_31 (j : ι) (F : MvPolynomial ι A) :
    (aeval (fun l => C (x l) + X l) F).coeff (Finsupp.single j 1) = eval x (pderiv j F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a =>
    have hNeInProof : (0 : ι →₀ ℕ) ≠ Finsupp.single j 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [coeff_C, hNeInProof]
  | add f g hf hg => rw [map_add, map_add, map_add, ← hf, ← hg]; simp
  | mul_X f n hf =>
    have hsum : ((aeval fun l => C (x l) + X l) f * (C (x n) + X n)).coeff (Finsupp.single j 1) =
        ((aeval fun l => C (x l) + X l) f).coeff (Finsupp.single j 1) * x n +
          ((aeval fun l => C (x l) + X l) f * X n).coeff (Finsupp.single j 1) := by
      exact coeffIdentity_138 _ _ _ _
    rw [map_mul, aeval_X, hsum, hf, coeff_mul_X', pderiv_mul, map_add, map_mul, map_mul, eval_X]
    by_cases hn : n = j
    · subst hn
      simp only [Finsupp.mem_support_iff, Finsupp.single_eq_same, ne_eq, one_ne_zero,
        not_false_eq_true, ↓reduceIte, tsub_self]
      rw [aevalEqEval_32, pderiv_X_self, map_one, mul_one]
    · have hn' : n ∉ (Finsupp.single j 1).support := by simp [hn]
      simp only [hn', ↓reduceIte]
      rw [pderiv_X_of_ne hn, map_zero, mul_zero, add_zero]

private theorem coeffConditionGtAdd_2 {Φ : ℕ → AddSubgroup A}
    (hmono : Monotone Φ) (honeImpl : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) {c k : ℕ}
    (hx : ∀ l, x l ∈ Φ c) (F : MvPolynomial ι A) (hF : ∀ a, F.coeff a ∈ Φ 0)
    (hdegImpl : ∀ b ∈ F.support, (b.sum fun _ e => e) ≤ k) :
    CoeffCondition_24 Φ (c * k) (aeval (fun l => C (x l) + X l) F) := by
  classical
  have hl : ∀ l, CoeffCondition_24 Φ c (C (x l) + X l : MvPolynomial ι A) :=
    fun l => coeffCondition_40 (coeffConditionMvPolynomial_4 (hx l)) (coeffConditionMvPolynomial_3 hmono honeImpl c l)
  rw [F.as_sum, map_sum]
  refine coeffConditionMembership _ _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  have hprodImpl := coeffConditionMemProd honeImpl hmul b.support (fun i => (C (x i) + X i) ^ b i)
    (fun i => b i * c) fun i _ => coeffCondition_48 honeImpl hmul (hl i) _
  have hsum : ∑ i ∈ b.support, b i * c ≤ c * k := by
    rw [← Finset.sum_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (hdegImpl b hb)
  exact coeffCondition_24 hmono (by omega) (coeffCondition_30 hmul (coeffConditionMvPolynomial_4 (hF b)) hprodImpl)

end Expansion

private theorem gcongrInProof {p : ℕ} {K S η : Type} [Field K] [CommRing S]
    [Algebra K S] {n : ℕ} {w : η → WittVector p S} (hmono : Monotone (submoduleInProof_17 p K n w))
    {c c' : ℝ} (h : c ≤ c') {a : WittVector p S} (ha : OfEquivEquivCondition p K n w c a) :
    OfEquivEquivCondition p K n w c' a :=
  fun j hj => hmono (by gcongr) (ha j hj)

private def addSubgroupWittVector_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (n : ℕ) (w : η → WittVector p S) (hmono : Monotone (submoduleInProof_17 p K n w))
    (hzeroImpl : OfEquivEquivCondition p K n w 0 0)
    (haddImpl : ∀ (c : ℕ) a b, OfEquivEquivCondition p K n w c a → OfEquivEquivCondition p K n w c b →
      OfEquivEquivCondition p K n w c (a + b) ∧ OfEquivEquivCondition p K n w c (-a)) (e : ℕ) :
    AddSubgroup (WittVector p S) where
  carrier := {a | OfEquivEquivCondition p K n w e a}
  add_mem' ha hb := (haddImpl e _ _ ha hb).1
  zero_mem' := gcongrInProof hmono (Nat.cast_nonneg e) hzeroImpl
  neg_mem' ha := (haddImpl e _ _ ha ha).2

private theorem addLePow_10 (c k : ℕ) : 3 * (c + c * k + k * (c * k)) ≤ (c + k + 2) ^ 4 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · have h3 : 3 ≤ c + k + 2 := by omega
    have hc1 : c ≤ c + k + 2 := by omega
    have hk : (k + 1) ^ 2 ≤ (c + k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc 3 * (c + c * k + k * (c * k)) ≤ 3 * c * (k + 1) ^ 2 := by nlinarith [Nat.zero_le (c * k)]
      _ ≤ (c + k + 2) * (c + k + 2) * (c + k + 2) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul h3 hc1) hk
      _ = (c + k + 2) ^ 4 := by ring

end ArithmeticFixedDegreeCondition_39

open ArithmeticFixedDegreeCondition_39 in
theorem hspanHcard : ArithmeticFixedDegreeCondition_39 := by
  intro hspanImpl hinv p _ m c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x w hcard hρ hx hJImpl
  obtain ⟨hHspan_5, hHspan_2, -, -, hint, hWittVector_18, hHspan_4, -⟩ := hspanImpl p K (m + 1) η S w
  have hzeroImpl : OfEquivEquivCondition p K (m + 1) w 0 0 := by simpa using hint 0
  let Φ := addSubgroupWittVector_3 p K (m + 1) w hHspan_5 hzeroImpl hWittVector_18
  have hmono : Monotone Φ := fun a b hab y hy =>
    gcongrInProof hHspan_5 (by exact_mod_cast hab) hy
  have honeImpl : (1 : WittVector p S) ∈ Φ 0 := by
    change OfEquivEquivCondition p K (m + 1) w ((0 : ℕ) : ℝ) 1
    simpa using hint 1
  have hmul : ∀ a b (y z : WittVector p S), y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b) :=
    fun a b y z hy hz => hHspan_4 a b y z hy hz
  have hx' : ∀ l, x l ∈ Φ c := hx
  have hconst : ∀ r : WittVector p K, WittVector.map (algebraMap K S) r ∈ Φ 0 := by
    intro r
    change OfEquivEquivCondition p K (m + 1) w ((0 : ℕ) : ℝ) _
    intro j _
    rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one]
    have := Submodule.smul_mem _ (r.coeff j) hHspan_2
    simpa using this
  let F : ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
    fun i => MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)
  have hexpImpl : ∀ i, CoeffCondition_24 Φ (c * k) (aeval (fun l => C (x l) + X l) (F i)) := by
    intro i
    refine coeffConditionGtAdd_2 x hmono honeImpl hmul hx' (F i) (fun a => ?_) fun b hb => ?_
    · rw [coeff_map]
      exact hconst _
    · exact (le_totalDegree (support_map_subset _ _ hb)).trans (hρ i)
  have hvalImpl : ∀ i, mvPolynomialWittVector p K x (ρ i) = (aeval (fun l => C (x l) + X l) (F i)).coeff 0 := by
    intro i
    rw [aevalEqEval_32, eval_map]
    rfl
  have h0 : ∀ l, (mvPolynomialWittVector_8 p ρ x l).coeff 0 = 0 ∧
      CoeffCondition_24 Φ (c * k) (mvPolynomialWittVector_8 p ρ x l) := by
    rintro (s | i)
    · exact ⟨coeff_zero_X _, coeffConditionMvPolynomial_3 hmono honeImpl _ _⟩
    · refine ⟨?_, ?_⟩
      · simp only [mvPolynomialWittVector_8, Sum.elim_inr, coeff_sub, coeff_C, ↓reduceIte]
        rw [hvalImpl i, sub_self]
      · simp only [mvPolynomialWittVector_8, Sum.elim_inr]
        refine coeffCondition_50 (hexpImpl i) (coeffConditionMvPolynomial_4 ?_)
        rw [hvalImpl i]
        exact hexpImpl i 0
  let M : Matrix (σ ⊕ ν) (σ ⊕ ν) (WittVector p S) :=
    Matrix.of fun i j => (mvPolynomialWittVector_8 p ρ x i).coeff (Finsupp.single j 1)
  have hM : ∀ i j, M i j ∈ Φ (c * k) := fun i j => (h0 i).2 _
  have hdetImpl : M.det = mvPolynomialWittVector p K x (matrixDependent ρ) := by
    have h11Impl : M.toBlocks₁₁ = 1 := by
      ext s s'
      simp [M, mvPolynomialWittVector_8, Matrix.toBlocks₁₁, Matrix.one_apply, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
    have h12 : M.toBlocks₁₂ = 0 := by
      ext s i
      simp [M, mvPolynomialWittVector_8, Matrix.toBlocks₁₂, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
    have memComplSingletonIff_2 : M.toBlocks₂₂ =
        (mvPolynomialWittVector p K x).mapMatrix (Matrix.of fun i j => pderiv (Sum.inr j) (ρ i)) := by
      ext i j
      simp only [M, mvPolynomialWittVector_8, Matrix.toBlocks₂₂, Matrix.of_apply, Sum.elim_inr,
        coeff_sub, coeff_C, RingHom.mapMatrix_apply, Matrix.map_apply]
      have hNeInProof : (0 : σ ⊕ ν →₀ ℕ) ≠ Finsupp.single (Sum.inr j) 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      simp only [hNeInProof, ↓reduceIte, sub_zero]
      rw [aevalEqEval_31, pderiv_map, eval_map]
      rfl
    rw [← Matrix.fromBlocks_toBlocks M, h11Impl, h12, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul, memComplSingletonIff_2, ← RingHom.map_det]
    rfl
  obtain ⟨a', ha', hHa⟩ := hJImpl.2
  let B : Matrix (σ ⊕ ν) (σ ⊕ ν) (WittVector p S) := a' • M.adjugate
  have hB : ∀ i j, B i j ∈ Φ (c + c * k + k * (c * k)) := by
    intro i j
    have := hmul _ _ _ _ hHa (kernelMemDim hmono honeImpl hmul M hM i j)
    exact hmono (Nat.add_le_add (Nat.le_add_right c (c * k)) (Nat.mul_le_mul_right _ hcard)) this
  have hMBound_8 : B * M = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hdetImpl, mul_comm a', ha', one_smul]
  obtain ⟨g, hg⟩ := hinv (WittVector p S) (σ ⊕ ν) Φ (c + c * k + k * (c * k)) T
    (mvPolynomialWittVector_8 p ρ x) B hmono honeImpl hmul
    (fun l => ⟨(h0 l).1, fun a => hmono ((Nat.le_add_left _ c).trans (Nat.le_add_right _ _))
      ((h0 l).2 a)⟩) hB hMBound_8
  refine ⟨g, fun l => ⟨(hg l).1, fun a => ?_, (hg l).2.2.1, (hg l).2.2.2⟩⟩
  exact hmono (Nat.mul_le_mul_right _ (addLePow_10 c k)) ((hg l).2.1 a)

end Arithmetic.FixedDegree
