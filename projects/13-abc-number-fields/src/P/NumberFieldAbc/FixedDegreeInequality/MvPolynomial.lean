import P.NumberFieldAbc.FixedDegreeInequality.Index2
import P.NumberFieldAbc.RelativeForm.BoundedDegree
import P.NumberFieldAbc.FixedDegreeInequality.First
import P.NumberFieldAbc.UniformEffectiveAlgebra.SupportCoeff

noncomputable section
namespace Arithmetic.FixedDegree
open Matrix Arithmetic.One
open Arithmetic.V.EffectiveForm (Bounded QuotOfSize boundedDegree_2)

section
variable {L ι : Type} [Field L] {n : ℕ}

private theorem sumLeCard_4 {α : Type} {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    (s : Finset α) (f : α → L)
    {X : ℝ} (hX : 0 ≤ X) (h : ∀ a ∈ s, w (f a) ≤ X) : w (∑ a ∈ s, f a) ≤ X := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hX
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hw _ _).trans (max_le (h a (Finset.mem_insert_self a s))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

private theorem detBound_4 (w : AbsoluteValue L ℝ) {m : ℕ} (A : Matrix (Fin m) (Fin m) L)
    (hA : ∀ a b, w (A a b) ≤ 1) : w A.det ≤ m.factorial ∧ (IsNonarchimedean w → w A.det ≤ 1) := by
  have term : ∀ σ : Equiv.Perm (Fin m), w (((Equiv.Perm.sign σ : ℤ) : L) * ∏ i, A (σ i) i) ≤ 1 :=
      fun σ => by
    have hs : w ((Equiv.Perm.sign σ : ℤ) : L) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [map_mul, hs, one_mul, map_prod]
    exact Finset.prod_le_one₀ (fun i _ => w.nonneg _) fun i _ => hA _ _
  rw [det_apply']
  refine ⟨(w.sum_le _ _).trans ?_, fun hw => sumLeCard_4 hw _ _ zero_le_one fun σ _ => term σ⟩
  refine (Finset.sum_le_card_nsmul _ _ 1 fun σ _ => term σ).trans ?_
  simp [Fintype.card_perm]

private theorem boundedDegreeEqSubmatrix (M : Matrix ι (Fin n) L) {m : ℕ} (hm : m ≤ n) (r : Fin m → ι)
    (f : Fin m → Fin n) :
    ∃ P : MvPolynomial (ι × Fin n) ℤ, Bounded ((n + 1) ^ 2) P ∧
      MvPolynomial.aeval (fun q : ι × Fin n => M q.1 q.2) P = (M.submatrix r f).det := by
  classical
  let A : Matrix (Fin m) (Fin m) (MvPolynomial (ι × Fin n) ℤ) :=
      Matrix.of fun a b => MvPolynomial.X (r a, f b)
  obtain ⟨-, -, hX, -, -, -, -, -, -, -, -, -, -, hdetImpl, -, -, -⟩ :=
    boundedDegree_2 (ι × Fin n) (Fin m) 1 0 0 0
  obtain ⟨mono, -⟩ := boundedDegree_2 (ι × Fin n) (Fin m) (m * (1 + m)) ((n + 1) ^ 2) A.det 0
  refine ⟨A.det, mono ?_ (by simpa using hdetImpl A fun a b => hX _), ?_⟩
  · have := Nat.mul_le_mul hm (Nat.add_le_add_left hm 1)
    nlinarith
  · rw [AlgHom.map_det]
    congr 1
    ext a b
    simp [A]

private theorem boundedDegreeEqLead (M : Matrix ι (Fin n) L) (r : Fin n → ι) (j : Fin (n + 1)) :
    ∃ P : MvPolynomial (ι × Fin n) ℤ, Bounded ((n + 1) ^ 2) P ∧
      MvPolynomial.aeval (fun q : ι × Fin n => M q.1 q.2) P = lead M r j :=
  boundedDegreeEqSubmatrix M j.is_le _ _

private theorem aevalAevalEqEvalEval (M : Matrix ι (Fin n) L) (τ : Fin n → ι) (h : ∀ i, lead M τ i ≠ 0) :
    ∃ (Y : Matrix ι (Fin n) L) (B : Matrix (Fin n) (Fin n) L), M = Y * B ∧
        (∀ i k, k < i → B i k = 0) ∧
      (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
      (∀ l i, Y l i * lead M τ i.succ = adjugateEqPerm M τ i l) ∧ ∀ a i, a < i → Y (τ a) i = 0 := by
  classical
  choose c h₁ h₂ h₃ using fun i : Fin n => sumIdentity_31 M τ i (h i.castSucc)
  let C : Matrix (Fin n) (Fin n) L := fun j i => c i j
  let d : Fin n → L := fun i => lead M τ i.succ / lead M τ i.castSucc
  have hd : ∀ i, d i ≠ 0 := fun i => div_ne_zero (h _) (h _)
  have hC : C.IsUpperTriangular := fun i j hji => h₂ j i hji
  have hDetDistinct_2 : IsUnit C.det := by
    rw [det_of_isUpperTriangular hC, Finset.prod_eq_one fun i _ => h₁ i]
    exact isUnit_one
  have _inst : Invertible C := C.invertibleOfIsUnitDet hDetDistinct_2
  have indepInProof_40 : C⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hC
  have diag : ∀ i, C⁻¹ i i = 1 := fun i => by
    have e := congrFun (congrFun (C.nonsing_inv_mul hDetDistinct_2) i) i
    rw [mul_apply, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), one_apply_eq] at e
    · simpa [C, h₁] using e
    · rcases lt_or_gt_of_ne hj with hj | hj
      · rw [indepInProof_40 hj, zero_mul]
      · rw [show C j i = 0 from hC hj, mul_zero]
  refine ⟨M * C * diagonal fun i => (d i)⁻¹, diagonal d * C⁻¹, ?_, fun i k hki => ?_, fun i => ?_,
    fun l i => ?_, fun a i hai => ?_⟩
  · rw [Matrix.mul_assoc (M * C), ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal,
      show (fun i => (d i)⁻¹ * d i) = fun _ => (1 : L) from funext fun i => inv_mul_cancel₀ (hd i),
          diagonal_one,
      Matrix.one_mul, mul_nonsing_inv_cancel_right _ _ hDetDistinct_2]
  · rw [diagonal_mul, indepInProof_40 hki, mul_zero]
  · rw [diagonal_mul, diag, mul_one]
    exact div_mul_cancel₀ _ (h _)
  · rw [mul_diagonal, mul_apply, evalIdentity_15 M τ i (h₁ i) (h₂ i) (h₃ i) l]
    simp only [C, d]
    field_simp
    rw [mul_right_comm, mul_div_cancel_right₀ _ (h _)]
  · rw [mul_diagonal, mul_apply]
    simp only [C]
    rw [h₃ i a hai, zero_mul]

private theorem submatrixIdentity_20 {M Y : Matrix ι (Fin n) L} {B : Matrix (Fin n) (Fin n) L}
    (hM : M = Y * B) {m : ℕ}
    (hm : m ≤ n) (r : Fin m → ι) (f : Fin m → Fin n)
    (h : ∀ a b (p : Fin n), m ≤ p → Y (r a) p * B p (f b) = 0) :
    M.submatrix r f = Y.submatrix r (Fin.castLE hm) * B.submatrix (Fin.castLE hm) f := by
  ext a b
  rw [hM, submatrix_apply, mul_apply, mul_apply]
  exact (castLEEqSum hm _ fun p hp => h a b p hp).symm

private theorem submatrixEqOne {Y : Matrix ι (Fin n) L} {τ : Fin n → ι} (hHahnSeriesIdentity : ∀ i, Y (τ i) i = 1)
    (hY0Impl : ∀ a i, a < i → Y (τ a) i = 0) {m : ℕ} (hm : m ≤ n) :
    (Y.submatrix (τ ∘ Fin.castLE hm) (Fin.castLE hm)).det = 1 := by
  rw [det_of_isLowerTriangular _ fun a b hab => ?_]
  · exact Finset.prod_eq_one fun a _ => hHahnSeriesIdentity _
  · exact hY0Impl _ _ (Fin.lt_def.2 (by simpa using hab))

private theorem leadEqSubmatrix {M Y : Matrix ι (Fin n) L} {B : Matrix (Fin n) (Fin n) L} (hM : M = Y * B)
    (hB : ∀ i k, k < i → B i k = 0) (r : Fin n → ι) (j : Fin (n + 1)) :
    lead M r j = (Y.submatrix (r ∘ Fin.castLE j.is_le) (Fin.castLE j.is_le)).det *
      ∏ b : Fin j, B (Fin.castLE j.is_le b) (Fin.castLE j.is_le b) := by
  rw [lead, submatrixIdentity_20 hM j.is_le _ _ fun a b p hp =>
      mul_eq_zero_of_right _ (hB p _ (Fin.lt_def.2 (by simp only [Fin.val_castLE]; omega))),
    det_mul, det_of_isUpperTriangular (M := B.submatrix _ _) fun a b hab =>
      hB _ _ (Fin.lt_def.2 (by simpa using hab))]
  rfl

private theorem leadEqSubmatrix_3 {M Y : Matrix ι (Fin n) L} {B : Matrix (Fin n) (Fin n) L}
    {τ : Fin n → ι}
    (hM : M = Y * B) (hB : ∀ i k, k < i → B i k = 0) (hHahnSeriesIdentity : ∀ i, Y (τ i) i = 1)
    (hY0Impl : ∀ a i, a < i → Y (τ a) i = 0) (i k : Fin n) :
    lead M τ i.castSucc * B i k =
      (M.submatrix (τ ∘ Fin.castLE i.2) (Function.update (Fin.castLE i.2) (Fin.last i) k)).det := by
  classical
  rw [submatrixIdentity_20 hM i.2 (τ ∘ Fin.castLE i.2)
      (Function.update (Fin.castLE i.2) (Fin.last i) k) fun a b p hp =>
      mul_eq_zero_of_left (hY0Impl _ _ (Fin.lt_def.2 (by simp only [Fin.val_castLE]; omega))) _,
    det_mul, submatrixEqOne hHahnSeriesIdentity hY0Impl, one_mul, det_of_isUpperTriangular fun a b hab => ?_,
        Fin.prod_univ_castSucc,
    leadEqSubmatrix hM hB, submatrixEqOne hHahnSeriesIdentity hY0Impl, one_mul]
  · simp only [submatrix_apply, Function.update_of_ne (Fin.castSucc_lt_last _).ne,
        Function.update_self]
    rfl
  · have hb : b ≠ Fin.last i := (lt_of_lt_of_le hab (Fin.le_last a)).ne
    simp only [submatrix_apply, Function.update_of_ne hb]
    exact hB _ _ (Fin.lt_def.2 (by simpa using hab))

private theorem univEqPow (a : Fin n) :
    ∑ j ∈ Finset.univ.filter (· < a), (2 : ℝ) ^ (j : ℕ) = 2 ^ (a : ℕ) - 1 := by
  have ha := a.2
  rw [Finset.sum_filter]
  simp only [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < (a : ℕ) then (2 : ℝ) ^ j else 0),
      ← Finset.sum_filter,
    show (Finset.range n).filter (· < (a : ℕ)) = Finset.range a by ext j; simp; omega,
    geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  norm_num

private theorem isNonarchimedeanInProof_2 {M Y : Matrix ι (Fin n) L} {B : Matrix (Fin n) (Fin n) L} {τ : Fin n → ι}
    (hM : M = Y * B)
    (hHahnSeriesIdentity : ∀ i, Y (τ i) i = 1) (hY0Impl : ∀ a i, a < i → Y (τ a) i = 0) {w : AbsoluteValue L ℝ}
    (hY : ∀ l i, w (Y l i) ≤ 1) (k : Fin n) {X : ℝ} (hX : ∀ l, w (M l k) ≤ X) (a : Fin n) :
    w (B a k) ≤ 2 ^ (a : ℕ) * X ∧ (IsNonarchimedean w → w (B a k) ≤ X) := by
  classical
  induction a using WellFoundedLT.induction with
  | _ a ih =>
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ X := (w.nonneg _).trans (hX (τ a))
  have single : ∑ j ∈ Finset.univ.filter (fun j => ¬ j < a), Y (τ a) j * B j k = B a k := by
    rw [Finset.sum_eq_single_of_mem a (by simp) fun j hj hjaImpl => ?_, hHahnSeriesIdentity, one_mul]
    rw [hY0Impl _ _ (lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) (Ne.symm hjaImpl)), zero_mul]
  have key : B a k = M (τ a) k + -∑ j ∈ Finset.univ.filter (· < a), Y (τ a) j * B j k := by
    rw [hM, mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < a), single]
    ring
  have htermImpl : ∀ j ∈ Finset.univ.filter (· < a), w (Y (τ a) j * B j k) ≤ 2 ^ (j : ℕ) * X ∧
      (IsNonarchimedean w → w (Y (τ a) j * B j k) ≤ X) := fun j hj => by
    have hj := ih j (Finset.mem_filter.1 hj).2
    rw [map_mul]
    exact ⟨(mul_le_of_le_one_left (w.nonneg _) (hY _ _)).trans hj.1,
      fun hw => (mul_le_of_le_one_left (w.nonneg _) (hY _ _)).trans (hj.2 hw)⟩
  rw [key]
  refine ⟨(w.add_le _ _).trans ?_, fun hw => (hw _ _).trans (max_le (hX _) ?_)⟩
  · rw [w.map_neg]
    have hs := (w.sum_le _ _).trans (Finset.sum_le_sum fun j hj => (htermImpl j hj).1)
    rw [← Finset.sum_mul, univEqPow] at hs
    linarith [hX (τ a)]
  · rw [w.map_neg]
    exact sumLeCard_4 hw _ _ xNeZeroIsHomogeneousXNotMem fun j hj => (htermImpl j hj).2 hw

end

theorem instDirectSumDecomposition : MatrixLeadCondition := by
  intro L ι _ n M τ h
  obtain ⟨Y, B, hM, hB, hBd, hSubgroupZModEqSubmodule, hY0Impl⟩ := aevalAevalEqEvalEval M τ h
  have hHahnSeriesIdentity : ∀ i, Y (τ i) i = 1 := fun i =>
    mul_right_cancel₀ (h i.succ) (((hSubgroupZModEqSubmodule (τ i) i).trans (leadIdentity_4 M τ i)).trans (one_mul _).symm)
  have factorialBound_21 : ∀ m ≤ n, (m.factorial : ℝ) ≤ 2 ^ n ^ 2 := fun m hm => by
    have h1 := (Nat.factorial_le hm).trans (Nat.factorial_le_pow n)
    have h2 : n ^ n ≤ 2 ^ n ^ 2 := by
      rw [sq, pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
    exact_mod_cast h1.trans h2
  refine ⟨Y, B, hM, hB, hBd, fun l i => ?_, fun i k => ?_, fun w hw c hc => ?_⟩
  · obtain ⟨a, ha, hae⟩ := boundedDegreeEqLead M (Function.update (τ : Fin n → ι) i l) i.succ
    obtain ⟨b, hb, hbe⟩ := boundedDegreeEqLead M τ i.succ
    refine ⟨a, b, ha, hb, by rw [hbe]; exact h _, ?_⟩
    rw [hbe, hae, mul_comm]
    exact hSubgroupZModEqSubmodule l i
  · obtain ⟨a, ha, hae⟩ := boundedDegreeEqSubmatrix M i.2 (τ ∘ Fin.castLE i.2)
      (Function.update (Fin.castLE i.2) (Fin.last i) k)
    obtain ⟨b, hb, hbe⟩ := boundedDegreeEqLead M τ i.castSucc
    refine ⟨a, b, ha, hb, by rw [hbe]; exact h _, ?_⟩
    rw [hbe, hae]
    exact leadEqSubmatrix_3 hM hB hHahnSeriesIdentity hY0Impl i k
  · have hMulEqAevalIdentity : ∀ l i, w (Y l i) ≤ 1 := fun l i =>
      le_of_mul_le_mul_right (by rw [one_mul, ← map_mul, hSubgroupZModEqSubmodule l i]; exact hw i l) (w.pos (h i.succ))
    have c1 : 1 ≤ c := hc.elim (fun hc => le_trans (one_le_pow₀ one_le_two) hc) And.left
    refine ⟨hMulEqAevalIdentity, fun k X hX i => ?_, fun τ' j => ?_⟩
    · obtain ⟨h₁, h₂⟩ := isNonarchimedeanInProof_2 hM hHahnSeriesIdentity hY0Impl hMulEqAevalIdentity k hX i
      have xNeZeroIsHomogeneousXNotMem : 0 ≤ X := (w.nonneg _).trans (hX (τ i))
      rcases hc with hc | ⟨-, hw'⟩
      · refine h₁.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hc) xNeZeroIsHomogeneousXNotMem)
        exact pow_le_pow_right₀ one_le_two (i.2.le.trans (Nat.le_self_pow two_ne_zero n))
      · exact (h₂ hw').trans (le_mul_of_one_le_left xNeZeroIsHomogeneousXNotMem c1)
    · rw [leadEqSubmatrix hM hB τ' j, leadEqSubmatrix hM hB τ j, submatrixEqOne hHahnSeriesIdentity hY0Impl, one_mul, map_mul]
      refine mul_le_mul_of_nonneg_right ?_ (w.nonneg _)
      obtain ⟨h₁, h₂⟩ := detBound_4 w (Y.submatrix (τ' ∘ Fin.castLE j.is_le) (Fin.castLE j.is_le))
        fun a b => hMulEqAevalIdentity _ _
      rcases hc with hc | ⟨-, hw'⟩
      · exact h₁.trans ((factorialBound_21 j j.is_le).trans hc)
      · exact (h₂ hw').trans c1

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.RelativeForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Fintype (card)

namespace MatrixRelativeInequalityAtCondition

variable {F : Type} [Field F]

theorem derivationEqAeval {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationInProof_2 c x P = aeval (Sum.elim c x) P := by
  rw [derivationInProof_2, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem aevalIdentity_15 {γ ι : Type} (c : γ → F) (x : ι → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem pderivEqAeval_2 {γ ι : Type} (c : γ → F) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem aevalIdentity_44 {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (subst c q)) = derivationInProof_2 c x (pderiv (Sum.inr l) q) := by
  rw [pderivEqAeval_2, aevalIdentity_15, derivationEqAeval]

theorem detEqUpdateCol_2 {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    [CommRing S] (f : R →+* S) (M : Matrix ι ι R) (b : ι → R) (v : ι → S)
    (h : (f.mapMatrix M).mulVec v = f ∘ b) (l : ι) :
    f M.det * v l = f (M.updateCol l b).det := by
  have key : (f.mapMatrix M).cramer (f ∘ b) = (f.mapMatrix M).det • v := by
    rw [← h, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hl := congrFun key l
  rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at hl
  rw [RingHom.map_det, RingHom.map_det, ← hl, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    Matrix.map_updateCol]

theorem boundedDegreeMvPolynomial_17 {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    Bounded g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (σ := τ) (g := g) (m := 1) (by simp [Nat.one_le_two_pow])
  · simpa using MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (σ := τ) (g := g) (m := 0) (by simp)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)

def matrixCard : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l =>
    Sum.elim (fun j => if l = .inl j then 1 else 0) (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def mvPolynomialInProof_654 (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

omit [Fintype σ] in
theorem boundedDegreeMatrixCard {g : ℕ} (hS : 𝓛.CardNatAbsCondition g) (a l : σ ⊕ Fin r) :
    Bounded (2 * g) (matrixCard 𝓛 a l) := by
  rcases a with j | i
  · exact boundedDegreeMvPolynomial_17 _ _
  · exact MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_5 (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem boundedDegreeMvPolynomial_49 (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    Bounded (2 * g) (mvPolynomialInProof_654 𝓛 i a) := by
  rcases a with j | i'
  · exact boundedDegreeMvPolynomial_17 _ _
  · simpa [mvPolynomialInProof_654] using boundedDegreeMvPolynomial_17 (τ := 𝓛.γ ⊕ (σ ⊕ Fin r)) (2 * g) False

variable {𝓛} {c : 𝓛.γ → F} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
  {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}

theorem uEqZero_7 (isIntegralInProof_181 : EtalePointTangentFrames 𝓛 c x V A) (u : σ ⊕ Fin r → F)
    (hu : ((derivationInProof_2 c x).mapMatrix (matrixCard 𝓛)).mulVec u = 0) : u = 0 := by
  have hσ : ∀ j, u (.inl j) = 0 := fun j => by
    have h := congrFun hu (.inl j)
    simpa [matrixCard, Matrix.mulVec, dotProduct, apply_ite] using h
  set J : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun i m => derivationInProof_2 c x (pderiv (.inr (.inr m)) (𝓛.ρ i)) with hJImpl
  have hdetImpl : J.det ≠ 0 := by
    have h := isIntegralInProof_181.hAevalNeZero
    rw [matrixDependent, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [hJImpl, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      AlgHom.coe_toRingHom]
    rw [aevalIdentity_44]
  have hvImpl : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := congrFun hu (.inr i)
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, matrixCard,
      Matrix.of_apply, Sum.elim_inr, Pi.zero_apply, Fintype.sum_sum_type, hσ, mul_zero,
      Finset.sum_const_zero, zero_add] at h
    simpa [hJImpl, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdetImpl hvImpl
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

theorem derivationNeZero (isIntegralInProof_181 : EtalePointTangentFrames 𝓛 c x V A) : derivationInProof_2 c x (matrixCard 𝓛).det ≠ 0 := by
  intro h0
  rw [RingHom.map_det] at h0
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hu0 (uEqZero_7 isIntegralInProof_181 u hu)

theorem derivationIdentity_46 (isIntegralInProof_181 : EtalePointTangentFrames 𝓛 c x V A) (i : σ) :
    ((derivationInProof_2 c x).mapMatrix (matrixCard 𝓛)).mulVec (V i) = derivationInProof_2 c x ∘ mvPolynomialInProof_654 𝓛 i := by
  funext a
  rcases a with j | i'
  · simp [Matrix.mulVec, dotProduct, matrixCard, mvPolynomialInProof_654, apply_ite, isIntegralInProof_181.dual i j]
  · simpa [Matrix.mulVec, dotProduct, matrixCard, mvPolynomialInProof_654] using isIntegralInProof_181.tangent i i'

end MatrixRelativeInequalityAtCondition

open MatrixRelativeInequalityAtCondition in
theorem hcardAeval_2 : MatrixRelativeInequalityAtCondition := by
  intro F _ _ s r g 𝓛 c x V A hS hg isIntegralInProof_181 a l
  have hsize : card (Fin s ⊕ Fin r) * (2 * g + card (Fin s ⊕ Fin r)) ≤ (g + 1) ^ 3 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have h1 : (s + r) * (2 * g + (s + r)) ≤ g * (3 * g) :=
      Nat.mul_le_mul hg (by omega)
    have h2 : (g + 1) ^ 3 = g * (3 * g) + (g ^ 3 + 3 * g + 1) := by ring
    exact h1.trans (h2 ▸ Nat.le_add_right _ _)
  refine ⟨((matrixCard 𝓛).updateCol l (mvPolynomialInProof_654 𝓛 a)).det, (matrixCard 𝓛).det, ?_, ?_, ?_, ?_⟩
  · refine MvPolynomialBoundedDegreeCondition.boundedDegree hsize (MvPolynomialBoundedDegreeCondition.boundedDegreeCard _ fun i j => ?_)
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact boundedDegreeMvPolynomial_49 𝓛 g a i
    · exact boundedDegreeMatrixCard 𝓛 hS i j
  · exact MvPolynomialBoundedDegreeCondition.boundedDegree hsize
      (MvPolynomialBoundedDegreeCondition.boundedDegreeCard _ fun i j => boundedDegreeMatrixCard 𝓛 hS i j)
  · rw [← derivationEqAeval]
    exact derivationNeZero isIntegralInProof_181
  · rw [← derivationEqAeval, ← derivationEqAeval]
    exact detEqUpdateCol_2 _ _ _ _ (derivationIdentity_46 isIntegralInProof_181 a) l

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
namespace ArithmeticFixedDegreeCondition_18

variable {F : Type} [Field F] {s r : ℕ}

theorem injectiveMatrix_20 (x : Fin s ⊕ Fin r → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (hx : ∀ l, x l ≠ 0)
    (hV : ∀ i j, V i (.inl j) = if i = j then 1 else 0) :
    Function.Injective (matrixInProof_153 x V).mulVec := by
  intro a b h
  funext j
  have h' := congrFun h (.inl j)
  simp only [Matrix.mulVec, dotProduct, matrixInProof_153, hV, ite_div, one_div, zero_div, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h'
  exact mul_left_cancel₀ (inv_ne_zero (hx _)) h'

theorem matrixIdentity_518 (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    (C : Matrix (Fin s) (Fin s) F) (a : Fin s) (l : Fin s ⊕ Fin r) :
    Matrix.vecMul (fun b => C b a) V l / x l = (matrixInProof_153 x V * C) l a := by
  simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, matrixInProof_153, Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by ring

end ArithmeticFixedDegreeCondition_18

open ArithmeticFixedDegreeCondition_18 in
theorem hmonoMatrix : ArithmeticFixedDegreeCondition_18 := by
  intro hminImpl F _ _ k s r x V Φ S J _ hx hV hLF hns
  obtain ⟨C, L, hC, hmono, hbdImpl, hsum, matrixCondition_94⟩ := hminImpl F (Fin s ⊕ Fin r) s (matrixInProof_153 x V) Φ S
    (injectiveMatrix_20 x V hx hV) fun w => ⟨(hLF w).1, (hLF w).2.1, (hLF w).2.2.1⟩
  refine ⟨matrixInProof_153 x V * C, L, ⟨⟨C, hC, rfl⟩, hmono, hbdImpl, hsum, matrixCondition_94⟩, fun a => ?_⟩
  by_contra hle
  replace hle := not_lt.mp hle
  refine hns ⟨fun b => C b a, fun h0 => hC (Matrix.det_eq_zero_of_column_eq_zero a
    fun b => congrFun h0 b), fun w => (hLF w).2.2.2 _ fun l => ?_, fun w l => ?_⟩
  · have hfunImpl : (fun l => Matrix.vecMul (fun b => C b a) V l / x l) =
        fun l => (matrixInProof_153 x V * C) l a := funext (matrixIdentity_518 x V C a)
    rw [hfunImpl]
    exact (hbdImpl l a).1 w
  · rw [matrixIdentity_518]
    exact ((hbdImpl l a).2 w).trans (Real.exp_le_exp.mpr hle)

end Arithmetic.FixedDegree

end
