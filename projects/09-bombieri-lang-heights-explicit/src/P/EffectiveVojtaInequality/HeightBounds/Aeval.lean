module
public import P.EffectiveVojtaInequality.HeightBounds.System

@[expose] public section

noncomputable section
namespace Arithmetic.V.valuationInProof
open IsWeightedHomogeneousLogHeightTheory AbcStatement NumberField Height MvPolynomial Module

namespace FramesImpl

variable {K F : Type} [Field K] [Field F]

def FramesCondition (z : PointImpl K F) (y : K) (y' : F) : Prop := ∃ h : y ∈ z.A, z.φ ⟨y, h⟩ = y'

variable {z : PointImpl K F}

theorem FramesCondition.totalDegreeEqC (a : z.A) : FramesCondition z a (z.φ a) := ⟨a.2, rfl⟩

theorem FramesCondition.aevalEqC {y : K} {y' : F} (h : FramesCondition z y y') : z.val y = y' := by
  obtain ⟨hy, rfl⟩ := h
  unfold PointImpl.val
  simp [hy]

theorem FramesCondition.yInProof {y : K} {y' y'' : F} (h : FramesCondition z y y') (e : y' = y'') : FramesCondition z y y'' :=
  e ▸ h

theorem FramesCondition.aEqZero {y' : F} (h : FramesCondition z 0 y') : y' = 0 := by
  obtain ⟨h0, rfl⟩ := h
  have e : (⟨0, h0⟩ : z.A) = 0 := rfl
  rw [e, map_zero]

theorem FramesCondition.add {a b : K} {a' b' : F} (ha : FramesCondition z a a') (hb : FramesCondition z b b') :
    FramesCondition z (a + b) (a' + b') := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  exact ⟨z.A.add_mem ha hb, map_add z.φ ⟨a, ha⟩ ⟨b, hb⟩⟩

theorem FramesCondition.intermediateFieldGt {a b : K} {a' b' : F} (ha : FramesCondition z a a') (hb : FramesCondition z b b') :
    FramesCondition z (a - b) (a' - b') := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  exact ⟨z.A.sub_mem ha hb, map_sub z.φ ⟨a, ha⟩ ⟨b, hb⟩⟩

theorem FramesCondition.mul {a b : K} {a' b' : F} (ha : FramesCondition z a a') (hb : FramesCondition z b b') :
    FramesCondition z (a * b) (a' * b') := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  exact ⟨z.A.mul_mem ha hb, map_mul z.φ ⟨a, ha⟩ ⟨b, hb⟩⟩

theorem FramesCondition.natAbsMvPolynomial (n : ℤ) : FramesCondition z (n : K) (n : F) := by
  simpa using FramesCondition.totalDegreeEqC (z := z) (n : z.A)

theorem FramesCondition.natCast (n : ℕ) : FramesCondition z (n : K) (n : F) := by
  simpa using FramesCondition.totalDegreeEqC (z := z) (n : z.A)

theorem FramesCondition.fderivIdentity {a : K} {a' : F} (ha : FramesCondition z a a') (hi : a⁻¹ ∈ z.A) : FramesCondition z a⁻¹ a'⁻¹ := by
  refine ⟨hi, ?_⟩
  obtain ⟨ha, rfl⟩ := ha
  by_cases h0 : a = 0
  · have e1 : (⟨a, ha⟩ : z.A) = 0 := Subtype.ext h0
    have e2 : (⟨a⁻¹, hi⟩ : z.A) = 0 := Subtype.ext (by simp [h0])
    rw [e1, e2, map_zero, inv_zero]
  · have e : (⟨a⁻¹, hi⟩ : z.A) * ⟨a, ha⟩ = 1 := Subtype.ext (inv_mul_cancel₀ h0)
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, e, map_one])

theorem FramesCondition.mprInProof {ι : Type} (s : Finset ι) {a : ι → K} {a' : ι → F} (h : ∀ i, FramesCondition z (a i) (a' i)) :
    FramesCondition z (∑ i ∈ s, a i) (∑ i ∈ s, a' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using FramesCondition.totalDegreeEqC (z := z) 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

theorem FramesCondition.det {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n K} {M' : Matrix n n F}
    (h : ∀ i j, FramesCondition z (M i j) (M' i j)) : FramesCondition z M.det M'.det := by
  choose hm hvImpl using h
  let N : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hm i j⟩
  have e1 : ((N.det : z.A) : K) = M.det := by
    rw [show ((N.det : z.A) : K) = z.A.subtype N.det from rfl, RingHom.map_det]
    congr 1
  have e2 : z.φ N.det = M'.det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact hvImpl i j
  have h := FramesCondition.totalDegreeEqC (z := z) N.det
  rwa [e2, e1] at h

theorem FramesCondition.aeval {ι : Type} {X : ι → K} {x : ι → F} (hX : ∀ l, FramesCondition z (X l) (x l))
    (p : MvPolynomial ι ℤ) : FramesCondition z (aeval X p) (aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using FramesCondition.natAbsMvPolynomial (z := z) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p l hp => simpa using hp.mul (hX l)

theorem mvPolynomialIdentity_9 [CharZero K] {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation ℚ K K) (Y : ι → K)
    (p : MvPolynomial ι ℤ) : D (aeval Y p) = ∑ l, aeval Y (pderiv l p) * D (Y l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    have hs : ∀ l, aeval Y (pderiv l (p * X n)) = aeval Y (pderiv l p) * Y n + if l = n then aeval Y p else 0 := by
      intro l
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : l = n
      · subst h
        simp only [pderiv_X_self, map_one, mul_one, ↓reduceIte]
        ring
      · simp [pderiv_X_of_ne (Ne.symm h), h, mul_comm]
    have hsum : ∑ l, aeval Y (pderiv l p) * Y n * D (Y l) = Y n * ∑ l, aeval Y (pderiv l p) * D (Y l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [Finset.sum_congr rfl fun l _ => by rw [hs l, add_mul], Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hsum]
    ring

theorem huDivEqMulInv [CharZero K] (D : Derivation ℚ K K) (c : ℕ) {p q : K} {p' q' dp dq : F} (hp : FramesCondition z p p')
    (hq : FramesCondition z q q') (hDegreeOfNeZero : q⁻¹ ∈ z.A) (hdpImpl : FramesCondition z (D p) dp) (hDLtQ : FramesCondition z (D q) dq)
    (hu : (p / q + c)⁻¹ ∈ z.A) :
    FramesCondition z (D (p / q + c) / (p / q + c)) ((dp * q' - p' * dq) / q' ^ 2 / (p' / q' + c)) := by
  have hu' : FramesCondition z (p / q + c) (p' / q' + c) := by
    simp only [div_eq_mul_inv]
    exact (hp.mul (hq.fderivIdentity hDegreeOfNeZero)).add (FramesCondition.natCast c)
  have e : D (p / q + c) / (p / q + c) = q⁻¹ * q⁻¹ * (q * D p - p * D q) * (p / q + c)⁻¹ := by
    rw [map_add, D.leibniz_div, D.map_natCast, add_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [e]
  exact ((((hq.fderivIdentity hDegreeOfNeZero).mul (hq.fderivIdentity hDegreeOfNeZero)).mul ((hq.mul hdpImpl).intermediateFieldGt (hp.mul hDLtQ))).mul (hu'.fderivIdentity hu)).yInProof
    (by ring)

theorem inlIdentity_27 (S : System) {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hx : S.OrderReductionHypotheses x v) (s : S.σ)
    (w : S.σ ⊕ S.ν → F) (h1 : ∀ t, w (.inl t) = if s = t then 1 else 0)
    (h2 : ∀ i, ∑ l, w l * aeval x (pderiv l (S.ρ i)) = 0) : w = v s := by
  obtain ⟨-, hdetImpl, hv1, hv2Impl⟩ := hx
  set δ : S.ν → F := fun j => w (.inr j) - v s (.inr j) with hδ
  have hmul : (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).mulVec δ = 0 := by
    funext i
    have e1 := h2 i
    have e2 := hv2Impl s i
    rw [Fintype.sum_sum_type] at e1 e2
    simp only [h1] at e1
    simp only [hv1] at e2
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, hδ]
    rw [Finset.sum_congr rfl fun j _ => (by ring : aeval x (pderiv (.inr j) (S.ρ i)) * (w (.inr j) - v s (.inr j)) =
      w (.inr j) * aeval x (pderiv (.inr j) (S.ρ i)) - v s (.inr j) * aeval x (pderiv (.inr j) (S.ρ i))),
      Finset.sum_sub_distrib]
    linear_combination e1 - e2
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdetImpl hmul
  funext l
  cases l with
  | inl t => rw [h1, hv1]
  | inr j => exact sub_eq_zero.1 (congrFun h0 j)

def imLmEqReLm {S : System} {lead : S.B → S.σ} (M : S.ModelInProof lead) (k : S.Frame) (i : Fin M.P.n) : M.P.K :=
  S.inlInProof_8 lead M.X k (M.free i)

end FramesImpl

open FramesImpl

theorem univCondition_3 : UnivCondition_6 := by
  intro hFV S lead M ε hε
  classical
  obtain ⟨G₀, hG₀⟩ := hFV M.P
    {k : S.Frame // (∀ i, imLmEqReLm M k i ≠ 0) ∧ M.P.matrixDet (imLmEqReLm M k) ≠ 0} (fun k => imLmEqReLm M k.1)
    (fun k => k.2.1) (fun k => k.2.2) ε hε
  refine ⟨G₀ ∪ Finset.univ.image (fun l => (M.X l)⁻¹) ∪
    Finset.univ.image (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.aevalEqPolynomial p.1 (M.X p.2)) ∪
    Finset.univ.image (fun p : S.Frame × Fin M.P.n => (imLmEqReLm M p.1 p.2)⁻¹), fun d => ?_⟩
  obtain ⟨C, hC⟩ := hG₀ d (Set.mem_univ d)
  refine ⟨C, ?_⟩
  intro F _ _ hd x v z hx _ hG hq hX a b ha hb
  have hXv : ∀ l, FramesCondition z (M.X l) (x l) := hX
  have hinv : ∀ l, (M.X l)⁻¹ ∈ z.A := fun l => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))
  have hValuationIff_2 : ∀ j l, M.P.aevalEqPolynomial j (M.X l) ∈ z.A := fun j l => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.aevalEqPolynomial p.1 (M.X p.2)) (Finset.mem_univ (j, l)))))
  have hUinv : ∀ k i, (imLmEqReLm M k i)⁻¹ ∈ z.A := fun k i => hG _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun p : S.Frame × Fin M.P.n => (imLmEqReLm M p.1 p.2)⁻¹) (Finset.mem_univ (k, i))))
  have hderImpl : ∀ j l, FramesCondition z (M.P.aevalEqPolynomial j (M.X l)) (v (M.free j).1 l) := by
    intro j
    have hw : (fun l => z.φ ⟨_, hValuationIff_2 j l⟩) = v (M.free j).1 := by
      refine inlIdentity_27 S hx _ _ (fun t => ?_) (fun i => ?_)
      · have e := M.dual j t
        by_cases h : (M.free j).1 = t
        · rw [if_pos h] at e
          have e' : (⟨_, hValuationIff_2 j (.inl t)⟩ : z.A) = 1 := Subtype.ext e
          simp only [e', map_one, if_pos h]
        · rw [if_neg h] at e
          have e' : (⟨_, hValuationIff_2 j (.inl t)⟩ : z.A) = 0 := Subtype.ext e
          simp only [e', map_zero, if_neg h]
      · have hvImpl := FramesCondition.mprInProof Finset.univ fun l =>
          (FramesCondition.aeval hXv (pderiv l (S.ρ i))).mul (FramesCondition.totalDegreeEqC (z := z) ⟨_, hValuationIff_2 j l⟩)
        rw [← mvPolynomialIdentity_9, M.zero i, map_zero] at hvImpl
        rw [← hvImpl.aEqZero]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact fun l => ⟨hValuationIff_2 j l, congrFun hw l⟩
  have hU : ∀ k i, FramesCondition z (imLmEqReLm M k i) (S.inlInProof_8 lead x k (M.free i)) := by
    intro k i
    simp only [imLmEqReLm, System.inlInProof_8, div_eq_mul_inv]
    exact ((hXv _).mul ((hXv _).fderivIdentity (hinv _))).add (FramesCondition.natCast _)
  have hJImpl : ∀ k, FramesCondition z (M.P.matrixDet (imLmEqReLm M k)) (S.matrixLead lead x v k) := by
    intro k
    have h := FramesCondition.det (z := z) (M := Matrix.of fun i j => M.P.aevalEqPolynomial j (imLmEqReLm M k i) / imLmEqReLm M k i)
      fun i j => huDivEqMulInv (M.P.aevalEqPolynomial j) (k.2.2 (M.free i) : ℕ) (hXv _) (hXv _) (hinv _) (hderImpl j _)
        (hderImpl j _) (hUinv k i)
    refine h.yInProof ?_
    rw [System.matrixLead, ← Matrix.det_submatrix_equiv_self M.free, ← Matrix.det_transpose]
    rfl
  have hLeadDistinct : ∀ k, (S.matrixLead lead x v k ≠ 0 ∧ ∀ t, S.inlInProof_8 lead x k t ≠ 0) →
      (∀ i, imLmEqReLm M k i ≠ 0) ∧ M.P.matrixDet (imLmEqReLm M k) ≠ 0 := by
    rintro k ⟨hj, hu⟩
    refine ⟨fun i h0 => hu (M.free i) ?_, fun h0 => hj ?_⟩
    · have h := hU k i
      rw [h0] at h
      exact h.aEqZero
    · have h := hJImpl k
      rw [h0] at h
      exact h.aEqZero
  have key := hC F hd z (fun g hg => hG g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hg)))) hq (fun w => ⟨a w, hLeadDistinct _ (ha w)⟩) (fun w => ⟨b w, hLeadDistinct _ (hb w)⟩)
  refine le_trans (le_of_eq ?_) key
  unfold infinitePlaceMult
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact Finset.sum_congr rfl fun w _ => by dsimp only; rw [(hJImpl (a w)).aevalEqC]
  · refine finsum_congr fun w => ?_
    dsimp only
    have hiff : (∃ t, w (S.inlInProof_8 lead x (b w) t) ≠ 1) ↔ ∃ i, w (z.val (imLmEqReLm M (b w) i)) ≠ 1 := by
      have hvImpl : ∀ i, z.val (imLmEqReLm M (b w) i) = S.inlInProof_8 lead x (b w) (M.free i) := fun i => (hU (b w) i).aevalEqC
      simp only [hvImpl]
      exact ⟨fun ⟨t, h⟩ => ⟨M.free.symm t, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, h⟩⟩
    rw [(hJImpl (b w)).aevalEqC]
    by_cases h : ∃ t, w (S.inlInProof_8 lead x (b w) t) ≠ 1
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

end Arithmetic.V.valuationInProof
