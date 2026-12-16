module
public import P.EffectiveVojtaInequality.SizeArithmetic.Germ
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg2

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Matrix
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition MvPolynomialMaxCondition supportCoeff)
open Fintype (card)

theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem sizePos (L : ℕ) : 0 < size L := by unfold size; positivity

theorem sizeBound_4 (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

theorem powLeSize_6 {a L : ℕ} (h : a ≤ L) : 2 ^ 2 ^ a ≤ size L := sizeBound_2 h

theorem nLePow_2 {n a : ℕ} (h : n ≤ a) : n ≤ 2 ^ a := h.trans Nat.lt_two_pow_self.le

theorem sizeBound_3 (L : ℕ) : L ≤ size L :=
  (nLePow_2 le_rfl).trans (nLePow_2 le_rfl)

@[simp] theorem dimEqOne (a : ℕ) : dimInProof a 0 = 1 := by simp [dimInProof]

theorem dimIdentity_5 (a k : ℕ) : dimInProof a (k + 1) = 1000 * (a + 1) * dimInProof a k := by
  simp only [dimInProof, pow_succ]; ring

theorem dimIdentity_6 (a k k' : ℕ) : dimInProof a (k + k') = dimInProof a k * dimInProof a k' := by
  simp only [dimInProof, pow_add]

theorem dimPos (a k : ℕ) : 0 < dimInProof a k := by unfold dimInProof; positivity

theorem dimBound_2 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : dimInProof a k ≤ dimInProof a k' :=
  Nat.pow_le_pow_right (by omega) h

theorem dimBound_10 {a a' : ℕ} (k : ℕ) (h : a ≤ a') : dimInProof a k ≤ dimInProof a' k :=
  Nat.pow_le_pow_left (by omega) k

theorem dimBound_8 {a a' k k' : ℕ} (ha : a ≤ a') (hk : k ≤ k') : dimInProof a k ≤ dimInProof a' k' :=
  (dimBound_10 k ha).trans (dimBound_2 a' hk)

theorem aLtDim_2 (a : ℕ) : a < dimInProof a 1 := by simp [dimInProof]; omega

theorem aLtDim {a k : ℕ} (hk : 0 < k) : a < dimInProof a k :=
  (aLtDim_2 a).trans_le (dimBound_2 a hk)

theorem dimBound_6 (a k : ℕ) : 2 * dimInProof a k ≤ dimInProof a (k + 1) := by
  rw [dimIdentity_5]; exact Nat.mul_le_mul_right _ (by omega)

theorem sizeInProof_2 {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (ecInProof_2 : X ≤ X')
    (hb : b ≤ b') (h : MatrixDerivationCondition X b P) : MatrixDerivationCondition X' b' P :=
  ⟨h.1.trans hb, h.2.trans ((Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left ecInProof_2 _))⟩

theorem sizedInProof {X X' L L' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {f : K} (hX : 1 ≤ X)
    (ecInProof_2 : X ≤ X') (hL : L ≤ L') (h : SizedImpl X L y f) : SizedImpl X' L' y f := by
  obtain ⟨P, hP, hs, he⟩ := h
  exact ⟨P, hP, sizeInProof_2 hX ecInProof_2 (sizeBound_2 hL) hs, he⟩

theorem mvPolynomialInProof_245 {σ : Type} {N : ℕ} (hN : 1 ≤ N) (i : σ) :
    MatrixDerivationCondition N 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨by simp [totalDegree_X], ?_⟩
  rw [show (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl,
    Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffLeNatAbs]
  simpa using hN

theorem mvPolynomialInProof_249 {σ : Type} {N b : ℕ} (hb : 1 ≤ b) (n : ℤ) (hn : n.natAbs ≤ N) :
    MatrixDerivationCondition N b (C n : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  rw [show (C n : MvPolynomial σ ℤ) = monomial 0 n from rfl,
    Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffLeNatAbs]
  exact hn.trans (by simpa using Nat.le_self_pow (by omega) N)

section Point
variable {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F)

theorem evalIdentity_13 (y : z.A) : z.val y = z.φ y := by
  unfold Arithmetic.V.PointImpl.val; simp [y.2]

theorem addNePadicValRat {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  have := evalIdentity_13 z (⟨x, hx⟩ + ⟨y, hy⟩)
  rw [map_add, ← evalIdentity_13 z ⟨x, hx⟩, ← evalIdentity_13 z ⟨y, hy⟩] at this
  exact this

theorem algebraMapInProof_2 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  have := evalIdentity_13 z (⟨x, hx⟩ * ⟨y, hy⟩)
  rw [map_mul, ← evalIdentity_13 z ⟨x, hx⟩, ← evalIdentity_13 z ⟨y, hy⟩] at this
  exact this

theorem mapNegNegMemEq {x : K} (hx : x ∈ z.A) : z.val (-x) = -z.val x := by
  have := evalIdentity_13 z (-⟨x, hx⟩)
  rw [map_neg, ← evalIdentity_13 z ⟨x, hx⟩] at this
  exact this

theorem valuationBound_11 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [sub_eq_add_neg, addNePadicValRat z hx (z.A.neg_mem hy), mapNegNegMemEq z hy, sub_eq_add_neg]

theorem padicValIntIdentity (n : ℤ) : z.val (n : K) = n := by
  have := evalIdentity_13 z (n : z.A)
  rw [map_intCast] at this
  exact this

theorem padicValNatIdentity (n : ℕ) : z.val (n : K) = n := by exact_mod_cast padicValIntIdentity z n

theorem valuationEqOne : z.val (1 : K) = 1 := by exact_mod_cast padicValNatIdentity z 1

theorem valueEqZero_2 : z.val (0 : K) = 0 := by exact_mod_cast padicValNatIdentity z 0

theorem algebraMapEqSum {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, g i ∈ z.A) :
    (∑ i ∈ s, g i) ∈ z.A ∧ z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valueEqZero_2 z
  | insert i s hi ih =>
    have hg : g i ∈ z.A := h i (Finset.mem_insert_self i s)
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, addNePadicValRat z hg h1, h2]
    exact ⟨z.A.add_mem hg h1, rfl⟩

theorem prodIdentity_4 {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, g i ∈ z.A) :
    (∏ i ∈ s, g i) ∈ z.A ∧ z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valuationEqOne z
  | insert i s hi ih =>
    have hg : g i ∈ z.A := h i (Finset.mem_insert_self i s)
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, algebraMapInProof_2 z hg h1, h2]
    exact ⟨z.A.mul_mem hg h1, rfl⟩

theorem mvPolynomialIdentity_3 {ι : Type} (y : ι → K) (hy : ∀ i, y i ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval y P ∈ z.A ∧ z.val (aeval y P) = aeval (z.val ∘ y) P := by
  have e1 : aeval y P = ((aeval (fun i => (⟨y i, hy i⟩ : z.A)) P : z.A) : K) := by
    exact (MvPolynomial.comp_aeval_apply (fun i => (⟨y i, hy i⟩ : z.A))
      z.A.subtype.toIntAlgHom P).symm
  have e2 : z.val ∘ y = z.φ ∘ fun i => (⟨y i, hy i⟩ : z.A) := by
    funext i; exact evalIdentity_13 z ⟨y i, hy i⟩
  refine ⟨e1 ▸ Subtype.coe_prop _, ?_⟩
  rw [e1, evalIdentity_13, e2]
  exact MvPolynomial.comp_aeval_apply _ z.φ.toIntAlgHom P

theorem detEqMatrix {μ : Type} [Fintype μ] [DecidableEq μ] (M : Matrix μ μ K) (h : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  have e1 : M.det = ((Matrix.of fun i j => (⟨M i j, h i j⟩ : z.A)).det : K) := by
    exact ((RingHom.map_det z.A.subtype (Matrix.of fun i j => (⟨M i j, h i j⟩ : z.A))).trans
      (congrArg Matrix.det (Matrix.ext fun i j => rfl))).symm
  refine ⟨e1 ▸ Subtype.coe_prop _, ?_⟩
  rw [e1, evalIdentity_13, RingHom.map_det]
  congr 1
  ext i j
  exact (evalIdentity_13 z ⟨M i j, h i j⟩).symm

end Point

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

theorem sizedInProof_2 {X X' L L' : ℕ} {f : 𝒢.K} (hX : 1 ≤ X) (ecInProof_2 : X ≤ X') (hL : L ≤ L')
    (h : 𝒢.CoeffEvalCondition X L f) : 𝒢.CoeffEvalCondition X' L' f :=
  ⟨h.1, sizedInProof hX ecInProof_2 hL h.2⟩

theorem sizedInProof_5 {X X' L L' : ℕ} {κ : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (hX : 1 ≤ X)
    (ecInProof_2 : X ≤ X') (hL : L ≤ L') (h : 𝒢.LeadInlCarrier X L v) : 𝒢.LeadInlCarrier X' L' v :=
  ⟨h.1, fun a i => 𝒢.sizedInProof_2 hX ecInProof_2 hL (h.2 a i)⟩

theorem sizedInProof_27 {X X' L L' : ℕ} {κ β : Type} [Fintype κ] [Fintype β]
    {v : κ → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} (hX : 1 ≤ X) (ecInProof_2 : X ≤ X')
    (hL : L ≤ L') (h : 𝒢.AevalIdentityCondition_2 X L v u) : 𝒢.AevalIdentityCondition_2 X' L' v u :=
  ⟨𝒢.sizedInProof_5 hX ecInProof_2 hL h.1, h.2⟩

theorem lenInProof_2 {a a' X X' L L' : ℕ} {ι : Type} [Fintype ι] {f : ι → 𝒢.K} (ha : a ≤ a')
    (hX : 1 ≤ X) (ecInProof_2 : X ≤ X') (hL : L ≤ L') (h : 𝒢.FieldIdentitySubmatrixCondition a X L f) : 𝒢.FieldIdentitySubmatrixCondition a' X' L' f :=
  ⟨h.1.trans ha, fun l => ⟨𝒢.sizedInProof_2 hX ecInProof_2 hL (h.2 l).1, (h.2 l).2⟩⟩

theorem sizeDim {a X L k k' : ℕ} (hk : k' ≤ k) (h : 𝒢.IntermediateFieldValMaskMaskData a X L k) : 𝒢.IntermediateFieldValMaskMaskData a X L k' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun H hH hs => h.2.2.2 H hH ?_⟩
  exact sizeInProof_2 (by have := h.2.2.1; omega) le_rfl
    (sizeBound_2 (Nat.add_le_add_left (dimBound_2 a hk) L)) hs

theorem sumEqMul_12 {κ μ ι : Type} [Fintype μ] (P : Matrix κ μ 𝒢.K)
    (v : μ → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) (hP : ∀ a b, P a b ∈ 𝒢.z.A)
    (hvImpl : ∀ b l, v b (f l) ∈ 𝒢.z.A) :
    𝒢.mvPolynomialIffEval (fun a => ∑ b, P a b • v b) f = P.map 𝒢.z.val * 𝒢.mvPolynomialIffEval v f := by
  ext a l
  simp only [mvPolynomialIffEval, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
  rw [show (∑ b, P a b • v b) (f l) = ∑ b, P a b * v b (f l) by simp,
    (algebraMapEqSum 𝒢.z _ _ fun b _ => 𝒢.z.A.mul_mem (hP a b) (hvImpl b l)).2]
  exact Finset.sum_congr rfl fun b _ => algebraMapInProof_2 𝒢.z (hP a b) (hvImpl b l)

end Germ

theorem Germ.monotoneGtPow_3 (𝒢 : Germ ℚ) {a a' X X' L L' : ℕ} {J : ℝ} {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (ha : a ≤ a') (hX : 1 ≤ X) (ecInProof_2 : X ≤ X') (hL : L ≤ L') (hJImpl : 0 ≤ J)
    (h : 𝒢.GenElimCondition a X L J f) : 𝒢.GenElimCondition a' X' L' J f :=
  ⟨𝒢.lenInProof_2 ha hX ecInProof_2 hL h.1, h.2.trans (by gcongr)⟩

theorem sizeInProof_10 {σ : Type} {N L : ℕ} (hN : 1 ≤ N) (P : MvPolynomial σ ℤ)
    (hP : MatrixDerivationCondition N 2 P) : MatrixDerivationCondition N (size L) P :=
  sizeInProof_2 hN le_rfl (sizeBound_4 L) hP

section cardinalInProof_3
variable {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ}
  (aevalEqEvalEval : ∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X →
    card ι ≤ 2 ^ a → (∀ l, 𝒢.CoeffEvalCondition X L (y l)) → MatrixDerivationCondition X (size L) P →
      𝒢.CoeffEvalCondition X (L + dimInProof a 1) (aeval y P))
include aevalEqEvalEval

theorem dimInProof_7 (hs : 𝒢.s ≤ a) (ha : 0 < a) (hALeL : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.CoeffEvalCondition X L f) (hg : 𝒢.CoeffEvalCondition X L g) : 𝒢.CoeffEvalCondition X (L + dimInProof a 1) (f + g) := by
  have hS := Arithmetic.WittVectorMethod.NumberFieldSide.powLePowRightTotalDegreeNeg_2
  have h := aevalEqEvalEval (Fin 2) ![f, g] (MvPolynomial.X 0 + MvPolynomial.X 1) hs hALeL hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (sizeInProof_10 (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.1 (mvPolynomialInProof_245 (by omega) 0) (mvPolynomialInProof_245 (by omega) 1)))
  simpa using h

theorem polynomialIdentity_5 (hs : 𝒢.s ≤ a) (ha : 0 < a) (hALeL : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.CoeffEvalCondition X L f) (hg : 𝒢.CoeffEvalCondition X L g) : 𝒢.CoeffEvalCondition X (L + dimInProof a 1) (f * g) := by
  have hS := Arithmetic.WittVectorMethod.NumberFieldSide.powLePowRightTotalDegreeNeg_2
  have h := aevalEqEvalEval (Fin 2) ![f, g] (MvPolynomial.X 0 * MvPolynomial.X 1) hs hALeL hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (sizeInProof_10 (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.2.1 (mvPolynomialInProof_245 (by omega) 0) (mvPolynomialInProof_245 (by omega) 1)))
  simpa using h

theorem dimInProof_27 (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) {f : 𝒢.K} (hf : 𝒢.CoeffEvalCondition X L f) :
    𝒢.CoeffEvalCondition X (L + dimInProof a 1) (-f) := by
  have hS := Arithmetic.WittVectorMethod.NumberFieldSide.powLePowRightTotalDegreeNeg_2
  have h := aevalEqEvalEval (Fin 1) ![f] (-MvPolynomial.X 0) hs hALeL hX
    (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow)
    (fun l => by fin_cases l; simpa)
    (sizeInProof_2 (by omega) le_rfl (by have := sizeBound_4 L; omega)
      ((hS (Fin 1) X 1 1 (MvPolynomial.X 0) 0 hX).2.1 (mvPolynomialInProof_245 (by omega) 0)))
  simpa using h

theorem dimInProof_12 (hs : 𝒢.s ≤ a) (ha : 0 < a) (hALeL : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.CoeffEvalCondition X L f) (hg : 𝒢.CoeffEvalCondition X L g) : 𝒢.CoeffEvalCondition X (L + dimInProof a 1) (f - g) := by
  have hS := Arithmetic.WittVectorMethod.NumberFieldSide.powLePowRightTotalDegreeNeg_2
  have h := aevalEqEvalEval (Fin 2) ![f, g] (MvPolynomial.X 0 + -MvPolynomial.X 1) hs hALeL hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (sizeInProof_10 (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.1 (mvPolynomialInProof_245 (by omega) 0)
        ((hS (Fin 2) X 1 1 (MvPolynomial.X 1) 0 hX).2.1 (mvPolynomialInProof_245 (by omega) 1))))
  simpa [sub_eq_add_neg] using h

end cardinalInProof_3

end Arithmetic.V.SharpForm
