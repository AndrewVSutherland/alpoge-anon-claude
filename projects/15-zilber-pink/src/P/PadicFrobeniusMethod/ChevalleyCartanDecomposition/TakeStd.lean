import P.PadicFrobeniusMethod.FrobeniusLiftConnections.ComapSubmodule
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ToSubringDotProductNeg
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.AbsApplyAbsEqNatAbs

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.subalgebraInProof_2
open Matrix PureShimura PureShimura.L PureShimura.ChevalleyGroups
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Decompositions (StdIsUnitSepKaData ProjectiveVarietiesCondition diagonalFMembershipDiagonal)
variable {n N l l₀ R t d e k : ℕ} {H : SingleSubmoduleSpanCoprimeData N l} {H₀ : SingleSubmoduleSpanCoprimeData n l₀} {x y : ℤ}

section
variable (σ : Std H)
include σ
theorem polynomialIdentity_2 {i} (a : 0 ≤ H.wt i) (z : H.wt i ≠ 0) : ∃ k b s j, H.wt b = Pi.single k 1 ∧ H.L.c i b s ≠ 0 ∧ H.wt j + H.wt s = 0 ∧
    H.wt i = H.wt j + H.wt b ∧ 0 ≤ H.wt j := by
  obtain ⟨_, _, ν, cr⟩ := σ.existsTop_2 z
  obtain ⟨k, hk⟩ : ∃ k, 0 < H.wt i k * ν k := by
    by_contra! f
    have : H.wt i ⬝ᵥ ν ≤ 0 := Finset.sum_nonpos fun k _ => f k
    rw [cr.two] at this; omega
  have k1Impl : 0 < ν k := pos_of_mul_pos_right hk (a k)
  have k2Impl : 0 < H.wt i k := pos_of_mul_pos_left hk k1Impl.le
  obtain ⟨b, hb⟩ := σ.base.1 k
  obtain ⟨s, hs⟩ := Decompositions.transitionMapImpl cr (a := b) (by rw [hb]; simpa using k1Impl)
  obtain ⟨j, e⟩ := Decompositions.topInProof σ s
  have e2 : H.wt i = H.wt j + H.wt b := by rw [H.grImpl _ _ _ hs, eq_neg_of_add_eq_zero_right e]; abel
  refine ⟨k, b, s, j, hb, hs, (add_comm _ _).trans e, e2, fun u => ?_⟩
  have := congrFun e2 u
  have := a u
  by_cases f : u = k <;> simp_all
theorem submoduleMatrixValuePosLe {p : ℕ → Fin N → Prop} (h0 : ∀ i, H.wt i = 0 → p 0 i) (h : ∀ (M : ℕ) i k b s j, H.wt b = Pi.single k 1 → H.L.c i b s ≠ 0 →
    H.wt j + H.wt s = 0 → H.wt i = H.wt j + H.wt b → H.wt i ⬝ᵥ 1 = M + 1 → p M j → p (M + 1) i) (M : ℕ) :
    ∀ i, 0 ≤ H.wt i → H.wt i ⬝ᵥ 1 = M → p M i := by
  induction M with
  | zero => exact fun i a c => h0 i (by_contra fun z => (Decompositions.valuePos_14 a z).ne' c)
  | succ M ih =>
    intro i a c
    obtain ⟨k, b, s, j, p1, p2, p3Impl, primrecGtPair, primrecGt⟩ := polynomialIdentity_2 σ a fun z => by simp [z] at c; omega
    exact h M i k b s j p1 p2 p3Impl primrecGtPair c (ih j primrecGt (by rw [primrecGtPair, add_dotProduct, p1] at c; simpa using c))
theorem heightLogHeight (i) : (H.wt i ⬝ᵥ 1).natAbs < N ∧ ∀ k, (H.wt i k).natAbs < N := by
  have p : ∀ i, 0 ≤ H.wt i → (H.wt i ⬝ᵥ 1).natAbs < N ∧ ∀ k, (H.wt i k).natAbs < N := fun i a => by
    obtain ⟨M, c⟩ := Int.eq_ofNat_of_zero_le (dotProduct_nonneg_of_nonneg a zero_le_one)
    have := submoduleMatrixValuePosLe σ (p := fun M _ => Finset.range (M + 1) ⊆ Finset.univ.image fun j => (H.wt j ⬝ᵥ 1).natAbs)
      (fun i z => by simpa using ⟨i, by simp [z]⟩) (fun M i _ _ _ _ _ _ _ _ c ih => by
        rw [Finset.range_add_one]; exact Finset.insert_subset (Finset.mem_image.2 ⟨i, Finset.mem_univ _, by omega⟩) ih) M i a c
    have := (Finset.card_le_card this).trans Finset.card_image_le
    rw [Finset.card_range, Finset.card_univ, Fintype.card_fin] at this
    refine ⟨by omega, fun k => ?_⟩
    have q : H.wt i k * 1 ≤ H.wt i ⬝ᵥ 1 := Finset.single_le_sum (f := fun k => H.wt i k * 1) (fun k _ => by simpa using a k) (Finset.mem_univ k)
    have : 0 ≤ H.wt i k := a k
    omega
  refine (σ.base.2 i).elim (p i) fun a => ?_
  obtain ⟨j, e⟩ := Decompositions.topInProof σ i
  simpa [eq_neg_of_add_eq_zero_right e] using p j (eq_neg_of_add_eq_zero_right e ▸ neg_nonneg.2 a)
theorem singleIdentity_7 {i} (c : H.wt i ⬝ᵥ 1 = 1) : ∃ k, H.wt i = Pi.single k 1 := by
  have a := (σ.base.2 i).resolve_right fun a => (c ▸ one_pos : 0 < H.wt i ⬝ᵥ 1).not_ge (Finset.sum_nonpos fun k _ => by simpa using a k)
  obtain ⟨k, b, s, j, p1, -, -, primrecGtPair, primrecGt⟩ := polynomialIdentity_2 σ a fun z => by simp [z] at c
  rw [primrecGtPair, add_dotProduct, p1] at c
  exact ⟨k, by rw [primrecGtPair, p1, show H.wt j = 0 from by_contra fun z => (Decompositions.valuePos_14 primrecGt z).ne' (by simpa using c), zero_add]⟩
theorem lLeN : l ≤ N := σ.rank ▸ (Finset.card_filter_le _ _).trans (by simp)
theorem Sc.wt (s : Sc R H.L) (i k) : BoundedDegreeCondition_3 R 1 (H.wt i k) := by have := (heightLogHeight σ i).2 k; have := s.1; rw [BoundedDegreeCondition_3, pow_one]; omega
end
section
variable (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R)
include σ s h
theorem valuationBound_19 : (isKillingDistinct H.L ℤ).det.natAbs + 3 ≤ subgroupInProof R 3 := by
  have := (matrixDet_8 h s.1 s.isKillingDistinct).mapDomainEqDegree (k := 2) h (by nlinarith)
  have : 99 * subgroupInProof R 2 ≤ subgroupInProof R 3 := addEqMul_8 h
  have := xBound (k := 2) h
  omega
omit σ in
theorem natAbsLeSubgroup {i j m ν} (c : EvalDistinctExpSymCondition H i j m ν) : m.natAbs ≤ subgroupInProof R 3 := c.mEqMul ▸ (s.colIdentity h _ _ _ _).mapDomainEqDegree h ((by omega : 4 ≤ R).trans (Nat.le_self_pow (by omega) R))
theorem subalgebraInProof_57 {c : ℕ} (e : subgroupInProof R 3 ≤ c) (A : Type) [CommRing A] (u : IsUnit (c.factorial : A)) : StdIsUnitSepData H A ∧ StdIsUnitSepKaData H A ∧ subalgebraInProof_8 H A := by
  have γ := σ.valuationLtOne ((valuationBound_19 σ s h).trans e) u
  have ln := (lLeN σ).trans s.1
  have k : ∀ {d z}, BoundedDegreeCondition_3 R d z → d ≤ R ^ 2 → z ≠ 0 → IsUnit (z : A) := fun a b z => isUnitIdentity u z ((a.mapDomainEqDegree h b).trans ((ackBound_9 h (by omega)).trans e))
  obtain ⟨μ, hμ⟩ := vEqAdd h ln 2
  refine ⟨⟨γ, σ, fun d => isUnitIdentity u d.ne ((natAbsLeSubgroup s h d).trans e), μ, fun a b f => ?_⟩, ⟨γ, σ, fun i j a b => ?_,
    fun a b j => k ((s.wt σ a j).intermediateFieldGt h (s.wt σ b j)) (by nlinarith), fun i a b => k (s.c i a b) (by nlinarith)⟩, fun f a b j =>
      k (((s.wt σ a j).le h).intermediateFieldGt h (boundedDegreeLeRfl (by simpa using ln) fun i => (s.wt σ b i).mul (s.wt σ (f i) j))) (by nlinarith)⟩
  · obtain ⟨p, q⟩ := hμ (H.wt a - H.wt b) fun j => (s.wt σ a j).intermediateFieldGt h (s.wt σ b j)
    rw [← sub_dotProduct]
    exact k q (by nlinarith) (mt p (sub_ne_zero.2 f))
  · obtain ⟨m, ν, d⟩ := σ.arithmeticActionIdentity_3 a b
    exact ⟨m, ν, d, isUnitIdentity u d.ne ((natAbsLeSubgroup s h d).trans e)⟩
end

variable (H H₀) in
structure matrixInProof_2 (r : Fin N → Fin n) {K : Type} [Field K] (Q : Matrix (Fin N) (Fin n) K) : Prop where
  valuationLtOne : StdIsUnitSepKaData H K
  hm : ∀ x, Q * ad H₀.L K x = ad H.L K (Q *ᵥ x) * Q
  rtImpl : ∀ i, H.wt i ≠ 0 → H₀.wt (r i) ≠ 0 ∧ Q i (r i) ≠ 0 ∧ (∀ a, a ≠ i → Q a (r i) = 0) ∧ ∀ j, j ≠ r i → Q i j = 0
  evalGt : ∀ a j, H.wt a = 0 → H₀.wt j ≠ 0 → Q a j = 0
  idealEqLog : ∀ i k, H.wt i = Pi.single k 1 → Q i (r i) = 1
section
variable {r : Fin N → Fin n} {K : Type} [Field K] {Q : Matrix (Fin N) (Fin n) K} (q : matrixInProof_2 H H₀ r Q) {i j : Fin N}
include q
theorem matrixInProof_2.existsNeZeroInjective {A : FlipCondition n K} {B : FlipCondition N K} (e : Q * A = B * Q) (a : H.wt i ≠ 0) (b : H.wt j ≠ 0) : Q i (r i) * A (r i) (r j) = B i j * Q j (r j) := by
  have := congrFun₂ e i (r j)
  rwa [mul_apply, mul_apply, Finset.sum_eq_single_of_mem (r i) (Finset.mem_univ _) fun c _ f => by rw [(q.rtImpl i a).2.2.2 c f, zero_mul],
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun c _ f => by rw [(q.rtImpl j b).2.2.1 c f, mul_zero]] at this
theorem matrixInProof_2.E (a : H.wt i ≠ 0) : Q * (H₀.L.c (r i)).map (Int.cast : ℤ → K) = Q i (r i) • (H.L.c i).map (Int.cast : ℤ → K) * Q := by
  rw [← derivativeEqCoeff, ← derivativeEqCoeff, q.hm, ← matrixMapSmulEq]
  exact congrArg (ad H.L K · * Q) (funext fun c => by by_cases f : c = i <;> simp [f, (q.rtImpl i a).2.2.1 c])
theorem matrixInProof_2.optionEquivLeftEqAeval_3 (a : H.wt i ≠ 0) (e : H.wt i + H.wt j = 0) : (((H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i : ℤ) : K) ≠ 0 ∧
    ((H₀.L.c (r i) * H₀.L.c (r j) - H₀.L.c (r j) * H₀.L.c (r i)) (r i) (r i) : ℤ) =
      Q i (r i) * Q j (r j) * ((H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i : ℤ) := by
  obtain ⟨m, ν, c, u⟩ := q.valuationLtOne.arithmeticActionIdentity_3 i j a e
  have := q.existsNeZeroInjective (A := (Int.castRingHom K).mapMatrix (H₀.L.c (r i) * H₀.L.c (r j) - H₀.L.c (r j) * H₀.L.c (r i)))
    (B := (Q i (r i) * Q j (r j)) • (Int.castRingHom K).mapMatrix (H.L.c i * H.L.c j - H.L.c j * H.L.c i)) (by
      simp only [map_sub, map_mul, RingHom.mapMatrix_apply, Int.coe_castRingHom, Matrix.mul_sub, ← Matrix.mul_assoc, q.E a, q.E c.valueNeZero_32]
      simp only [Matrix.mul_assoc, q.E a, q.E c.valueNeZero_32, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul]
      module) a a
  exact ⟨c.mEqMul ▸ u.ne_zero, mul_left_cancel₀ (q.rtImpl i a).2.1 (this.trans (mul_comm _ _))⟩
end
variable (H H₀) in
def frameInProof (r : Fin N → Fin n) (t d : ℕ) (a : Fin N) (j : Fin n) : Prop := ∃ u v : ℤ, BoundedDegreeCondition_3 t d u ∧ BoundedDegreeCondition_3 t d v ∧
  ∀ (K : Type) [Field K] (Q : Matrix (Fin N) (Fin n) K), matrixInProof_2 H H₀ r Q → (v : K) ≠ 0 ∧ v * Q a j = u
theorem mvPolynomialEqEval (σ : Std H) (s : Sc R H.L) (s₀ : Sc R H₀.L) (h : 99 ≤ R) (r : Fin N → Fin n) (a j) : frameInProof H H₀ r R (R ^ 2) a j := by
  have z : ∀ {d a j}, (∀ (K : Type) [Field K] (Q : Matrix (Fin N) (Fin n) K), matrixInProof_2 H H₀ r Q → Q a j = 0) → frameInProof H H₀ r R d a j := fun f =>
    ⟨0, 1, zeroLeOneLePow, oneLePowCard h, fun K _ Q q => by simp [f K Q q]⟩
  have p : ∀ i, 0 ≤ H.wt i → H.wt i ≠ 0 → frameInProof H H₀ r R (5 * R) i (r i) := fun i a b => by
    obtain ⟨M, c⟩ := Int.eq_ofNat_of_zero_le (dotProduct_nonneg_of_nonneg a zero_le_one)
    obtain ⟨u, v, f1, f2, f3Impl⟩ := submoduleMatrixValuePosLe σ (p := fun M i => H.wt i ≠ 0 → frameInProof H H₀ r R (5 * M) i (r i)) (fun i z f => (f z).elim)
      (fun M i k b s' j p1 p2 p3Impl primrecGtPair _ ih i0 => by
        by_cases j0Impl : H.wt j = 0
        · exact ⟨1, 1, oneLePowCard h, oneLePowCard h, fun K _ Q q => by simp [q.idealEqLog i k (by rw [primrecGtPair, j0Impl, zero_add, p1])]⟩
        obtain ⟨u, v, f1, f2, f3Impl⟩ := ih j0Impl
        refine ⟨_, _, (f1.mul (s.colIdentity h j s' j j)).mul (s₀.c (r i) (r b) (r s')), (f2.mul (s₀.colIdentity h (r j) (r s') (r j) (r j))).mul (s.c i b s'),
          fun K _ Q q => ?_⟩
        obtain ⟨g1, g2⟩ := f3Impl K Q q
        obtain ⟨continuousLinearMapInProof, subgroupInProof_2⟩ := q.optionEquivLeftEqAeval_3 j0Impl p3Impl
        have decayLog := q.existsNeZeroInjective (q.E i0) (i := b) (by simp [p1]) (Decompositions.valueNeZero_30 p3Impl j0Impl)
        rw [q.idealEqLog b k p1, Matrix.smul_apply, map_apply, map_apply, smul_eq_mul, one_mul] at decayLog
        simp only [Int.cast_mul, subgroupInProof_2, decayLog, ← g2]
        exact ⟨mul_ne_zero (mul_ne_zero g1 (mul_ne_zero (mul_ne_zero (q.rtImpl j j0Impl).2.1 (q.rtImpl _ (Decompositions.valueNeZero_30 p3Impl j0Impl)).2.1) continuousLinearMapInProof))
          (q.valuationLtOne.str _ _ _ p2).ne_zero, by ring⟩) M i a c b
    have := (heightLogHeight σ i).1
    have := s.1
    exact ⟨u, v, f1.le h, f2.le h, f3Impl⟩
  have R2Impl : 5 * R + 4 ≤ R ^ 2 := by nlinarith
  by_cases a0 : H.wt a = 0
  · by_cases j0Impl : H₀.wt j = 0
    swap
    · exact z fun K _ Q q => q.evalGt a j a0 j0Impl
    refine ⟨cramer (isKillingDistinct H.L ℤ) (fun b => ∑ i, H.L.c b i i * if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i)) a, (isKillingDistinct H.L ℤ).det,
      (matrixDet_8 (d := 4) h s.1 fun b c => ?_).le h, (matrixDet_8 h s.1 s.isKillingDistinct).le h, fun K _ Q q => ⟨detIdentity_10 (H := H) (R := K) ▸ q.valuationLtOne.isKillingDistinct.ne_zero, ?_⟩⟩
    · rw [updateCol_apply]
      split_ifs
      exacts [(boundedDegreeLeRfl (by simpa using s.1) fun i => (s.c b i i).mul (e := 1) (by split_ifs; exacts [zeroLeOneLePow, s₀.c _ _ _])).le h, s.isKillingDistinct b c]
    have c : Q *ᵥ Pi.single j 1 ∈ submoduleInProof_108 H K {0} := fun i f => by simpa using (q.rtImpl i f).2.2.2 j fun g => (q.rtImpl i f).1 (g ▸ j0Impl)
    obtain ⟨t, e⟩ := σ.existsBaseDiagonalIdentity c
    have e2 : ∀ i, (((if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i) : ℤ)) : K) = ringHomEqSupport H t i i := fun i => by
      split_ifs with f
      · simp [ringHomEqSupport, f]
      · have := q.existsNeZeroInjective (q.hm (Pi.single j 1)) f f
        rw [derivativeEqCoeff, e, mul_comm] at this
        exact mul_right_cancel₀ (q.rtImpl i f).2.1 this
    have e3Impl := congrArg ((Int.castRingHom K) ∘ ·) (mulVec_cramer (isKillingDistinct H.L ℤ) fun b => ∑ i, H.L.c b i i * if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i))
    have := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 q.valuationLtOne.isKillingDistinct) (a₁ := ((isKillingDistinct H.L ℤ).det : K) • Q *ᵥ Pi.single j 1)
      (a₂ := (Int.castRingHom K) ∘ cramer (isKillingDistinct H.L ℤ) fun b => ∑ i, H.L.c b i i * if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i)) (funext fun b => by
        rw [mulVec_smul, Pi.smul_apply, ← single_one_dotProduct b (isKillingDistinct H.L K *ᵥ Q *ᵥ _), traceIdentity, e, derivativeEqCoeff]
        refine Eq.trans ?_ ((congrFun e3Impl b).symm.trans ((Int.castRingHom K).map_mulVec _ _ b))
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_sum, eq_intCast, e2]
        simp [ringHomEqSupport, trace])
    simpa using congrFun this a
  by_cases f : j = r a
  swap
  · exact z fun K _ Q q => (q.rtImpl a a0).2.2.2 j f
  subst f
  rcases σ.base.2 a with b | b
  · exact let ⟨u, v, f1, f2, f3Impl⟩ := p a b a0; ⟨u, v, f1.le h, f2.le h, f3Impl⟩
  obtain ⟨i, e⟩ := Decompositions.topInProof σ a
  have i0 := Decompositions.valueNeZero_30 e a0
  obtain ⟨u, v, f1, f2, f3Impl⟩ := p i (eq_neg_of_add_eq_zero_right e ▸ neg_nonneg.2 b) i0
  refine ⟨_, _, (f2.mul (s₀.colIdentity h (r a) (r i) (r a) (r a))).le h, (f1.mul (s.colIdentity h a i a a)).le h, fun K _ Q q => ?_⟩
  obtain ⟨g1, g2⟩ := f3Impl K Q q
  obtain ⟨continuousLinearMapInProof, subgroupInProof_2⟩ := q.optionEquivLeftEqAeval_3 a0 e
  simp only [Int.cast_mul, subgroupInProof_2, ← g2]
  exact ⟨mul_ne_zero (mul_ne_zero g1 (q.rtImpl i i0).2.1) continuousLinearMapInProof, by ring⟩
theorem den (σ : Std H) (s : Sc R H.L) (s₀ : Sc R H₀.L) (h : 99 ≤ R) (r : Fin N → Fin n) : ∃ (D : ℤ) (δ : Matrix (Fin N) (Fin n) ℤ),
    BoundedDegreeCondition_3 R (R ^ 5) D ∧ (∀ a j, BoundedDegreeCondition_3 R (R ^ 5) (δ a j)) ∧ ∀ (K : Type) [Field K] (Q : Matrix (Fin N) (Fin n) K), matrixInProof_2 H H₀ r Q →
      (D : K) ≠ 0 ∧ δ.map (Int.cast : ℤ → K) = (D : K) • Q := by
  choose u v f1 f2 f3Impl using fun p : Fin N × Fin n => mvPolynomialEqEval σ s s₀ h r p.1 p.2
  have c : ∀ T : Finset (Fin N × Fin n), R ^ 2 + R ^ 2 * T.card ≤ R ^ 5 := fun T => by
    have a : T.card ≤ R * R := T.card_le_univ.trans (by simpa using Nat.mul_le_mul s.1 s₀.1)
    rw [← mul_one_add, pow_add R 2 3]
    exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul h h])
  refine ⟨∏ p, v p, of fun a j => u (a, j) * ∏ p ∈ Finset.univ.erase (a, j), v p, (cardMembership_3 f2).le h (le_of_add_le_right (c _)),
    fun a j => ((f1 _).mul (cardMembership_3 f2)).le h (c _), fun K _ Q q =>
      ⟨by rw [Int.cast_prod]; exact Finset.prod_ne_zero_iff.2 fun p _ => (f3Impl p K Q q).1, Matrix.ext fun a j => ?_⟩⟩
  rw [map_apply, of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (a, j)), Int.cast_mul, Int.cast_mul, ← (f3Impl (a, j) K Q q).2]
  exact mul_right_comm _ _ _
section
variable {K : Type} [Field K] {w : diagonalFMembershipDiagonal l} {g g' : FlipCondition N K} (σ : Std H) (ht : ∀ v, w v ⬝ᵥ 1 = v ⬝ᵥ 1) (s : SubMatrixRelEqCases H w g g')
include σ ht s
theorem mulEqOneCommFderivIdentity : SubMatrixRelEqCases H w.symm g' g := ⟨mul_eq_one_comm.1 s.inv, s.hm.fderivIdentity s.inv, s.mon.fderivIdentity s.inv, fun a b k p q => by
  have e : H.wt b = w (H.wt a) := by rw [q, w.apply_symm_apply]
  obtain ⟨k', f⟩ := singleIdentity_7 σ (i := a) (by rw [← ht, ← e, p]; simp)
  have := congrFun₂ (show g' * g = 1 from mul_eq_one_comm.1 s.inv) a a
  rwa [mul_apply, Finset.sum_eq_single_of_mem b (Finset.mem_univ _) fun c _ u => by rw [s.mon.scalarColumnImage (by simp [f]) e c u, mul_zero],
    s.idealEqLog b a k' f e, mul_one, one_apply_eq] at this⟩
theorem matrixInProof_661 (δ : StdIsUnitSepKaData H K) {r} (e : ∀ a, H.wt a = w (H.wt (r a))) : matrixInProof_2 H H r g := ⟨δ, s.hm, fun i a =>
    have z : H.wt (r i) ≠ 0 := fun z => a (by rw [e, z, map_zero])
    ⟨z, let ⟨b, f⟩ := Decompositions.valueNeZero_27 s.inv (r i); not_not.1 (mt (s.mon.scalarColumnImage z (e i) b) f) ▸ f, s.mon.scalarColumnImage z (e i), fun j f => s.mon i j fun u =>
      f (H.one _ _ (w.injective ((e i).symm.trans u)) z).symm⟩,
  fun a j p q => s.mon a j fun u => q (w.map_eq_zero_iff.1 (u.symm.trans p)), fun i k p =>
    let ⟨k', f⟩ := singleIdentity_7 σ (i := r i) (by rw [← ht, ← e, p]; simp); s.idealEqLog i _ k' f (e i)⟩
end
theorem existsIsUnitFactorial_6 (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R) {w : diagonalFMembershipDiagonal l} (d : SubmoduleCenCondition H w) (c : ℕ) (e : subgroupInProof R 6 ≤ c) : ∃ δ δ' : FlipCondition N ℤ,
    (∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : FlipCondition N k, SubMatrixRelEqCases H w g g') →
      ∀ (A : Type) [CommRing A] (r : A), c.factorial * r = 1 → SubMatrixRelEqCases H w (aevalEqPolynomial_2 r δ) (aevalEqPolynomial_2 r δ') := by
  choose r hr using d.2.1
  choose r' hr' using d.1
  obtain ⟨D, δ, a1, a2, a3⟩ := den σ s s h r
  obtain ⟨D', δ', b1Impl, b2Impl, b3Impl⟩ := den σ s s h r'
  refine ⟨((c.factorial : ℤ) / D) • δ, ((c.factorial : ℤ) / D') • δ', fun ⟨k, _, u, g, g', q⟩ A _ x hx => ?_⟩
  have γ := (subalgebraInProof_57 σ s h ((ackBound_9 h (by omega)).trans e) k u).2.1
  obtain ⟨c1, c2⟩ := a3 k g (matrixInProof_661 σ d.2.2 q γ fun a => by rw [hr, w.apply_symm_apply])
  obtain ⟨c3Impl, ofNatCond⟩ := b3Impl k g' (matrixInProof_661 σ (fun v => by rw [← d.2.2, w.apply_symm_apply]) (mulEqOneCommFderivIdentity σ d.2.2 q) γ fun a => by
    rw [hr', w.symm_apply_apply])
  have AlgebraicNumbersProjCondition : 2 * R ^ 5 + 9 ≤ R ^ 6 := by have := Nat.le_self_pow (n := 5) (by omega) R; rw [pow_succ R 5]; nlinarith
  have z : ∀ {x y : ℤ}, BoundedDegreeCondition_3 R (2 * R ^ 5 + 8) x → BoundedDegreeCondition_3 R (2 * R ^ 5 + 8) y → (x : k) = y → x = y := fun a b f => sub_eq_zero.1 (by_contra fun o =>
    (isUnitIdentity u o (((a.intermediateFieldGt h b).mapDomainEqDegree h AlgebraicNumbersProjCondition).trans e)).ne_zero (by rw [Int.cast_sub, f, sub_self]))
  have i : ∀ D : ℤ, BoundedDegreeCondition_3 R (R ^ 5) D → (D : k) ≠ 0 → ∀ δ : FlipCondition N ℤ, ∃ y : A, y * D = 1 ∧ aevalEqPolynomial_2 x (((c.factorial : ℤ) / D) • δ) = aevalEqPolynomial_2 y δ := fun D a b δ =>
    ⟨x * ((c.factorial : ℤ) / D : ℤ), by
      rw [mul_assoc, ← Int.cast_mul, Int.ediv_mul_cancel (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial
        (Int.natAbs_pos.2 fun o => b (by rw [o, Int.cast_zero])) ((a.mapDomainEqDegree h (by omega)).trans e)))), Int.cast_natCast, mul_comm, hx],
      Matrix.ext fun i j => by simp only [aevalEqPolynomial_2, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_mul, mul_assoc]⟩
  obtain ⟨y, y1Impl, y2⟩ := i D a1 c1 δ
  obtain ⟨y', hRLeY, maxInProof⟩ := i D' b1Impl c3Impl δ'
  have en : ∀ a b, (δ a b : k) = D * g a b := congrFun₂ c2
  have en' : ∀ a b, (δ' a b : k) = D' * g' a b := congrFun₂ ofNatCond
  rw [y2, maxInProof]
  refine ⟨Matrix.ext fun a b => ?_, aevalInProof_4 fun j => Matrix.ext fun a b => ?_, fun a b f => ?_, fun a b j p f => ?_⟩
  · have := congrArg (Int.cast : ℤ → A) (z ((matrixDetDet s.1 a2 b2Impl a b).le h) (((a1.mul b1Impl).mul (e := 0) (y := if a = b then 1 else 0) (by
      split_ifs; exacts [oneLePowCard h, zeroLeOneLePow])).le h) (by
        have := congrFun₂ q.inv a b
        simp only [mul_apply, one_apply] at this ⊢
        push_cast
        rw [← this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [en, en', mul_mul_mul_comm]))
    rw [aevalEqPolynomial_2, aevalEqPolynomial_2, smul_mul_smul_comm]
    simp only [Matrix.smul_apply, mul_apply, map_apply, one_apply, smul_eq_mul] at this ⊢
    push_cast at this
    rw [this, ← mul_assoc, mul_mul_mul_comm, y1Impl, hRLeY, one_mul, one_mul]
  · have := congrArg (Int.cast : ℤ → A) (z ((a1.mul (matrixDetDet s.1 a2 (s.c j) a b)).le h) ((matrixDetDet (A := of fun a i => ∑ t, δ t j * H.L.c t a i) s.1
      (fun a i => boundedDegreeLeRfl (by simpa using s.1) fun t => (a2 t j).mul (s.c t a i)) a2 a b).le h) (by
        have := congrFun₂ (q.hm (Pi.single j 1)) a b
        rw [derivativeEqCoeff] at this
        simp only [ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
        push_cast
        simp only [en, mul_assoc, mul_left_comm _ (D : k), ← Finset.mul_sum, this]))
    rw [derivativeEqCoeff]
    simp only [aevalEqPolynomial_2, ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
    push_cast at this
    simp only [mul_assoc, mul_left_comm _ y, ← Finset.mul_sum, ← this]
    rw [← mul_assoc y D, y1Impl, one_mul]
  · simp [aevalEqPolynomial_2, z ((a2 a b).le h) zeroLeOneLePow (by rw [en, q.mon a b f, mul_zero, Int.cast_zero])]
  · simpa [aevalEqPolynomial_2, z ((a2 a b).le h) (a1.le h) (by rw [en, q.idealEqLog a b j p f, mul_one])] using y1Impl
theorem xMemSpan {M ι : Type} [Monoid M] [Fintype ι] {S : Set M} (f : M → ι) (i : Set.InjOn f (Submonoid.closure S)) {x}
    (m : x ∈ Submonoid.closure S) : ∃ L : List M, L.length ≤ Fintype.card ι ∧ (∀ y ∈ L, y ∈ S) ∧ L.prod = x := by
  obtain ⟨L, a, rfl⟩ := Submonoid.exists_list_of_mem_closure m
  induction e : L.length using Nat.strong_induction_on generalizing L with | _ n ih =>
  subst e
  by_cases! c : L.length ≤ Fintype.card ι
  · exact ⟨L, c, a, rfl⟩
  have t : ∀ j, (L.take j).prod ∈ Submonoid.closure S := fun j => list_prod_mem fun y u => Submonoid.subset_closure (a y (List.mem_of_mem_take u))
  obtain ⟨p, q, lt, e⟩ : ∃ p q : Fin L.length, p < q ∧ f (L.take p).prod = f (L.take q).prod := by
    obtain ⟨p, q, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin L.length => f (L.take j).prod) (by simpa using c)
    exact ne.lt_or_gt.elim (fun u => ⟨p, q, u, e⟩) fun u => ⟨q, p, u, e.symm⟩
  have e' : (L.take p ++ L.drop q).prod = L.prod := by rw [List.prod_append, i (t p) (t q) e, List.prod_take_mul_prod_drop]
  exact e' ▸ ih _ (by have := q.2; have : p.1 < q.1 := lt; simp; omega) _
    (fun y u => a y ((List.mem_append.1 u).elim List.mem_of_mem_take List.mem_of_mem_drop)) (e'.symm ▸ m) rfl
open Decompositions in
theorem submoduleMemPow (σ : Std H) (Λ : LtImpl l) (A : Type) [CommRing A] (B : Subring A) (γ : StdIsUnitSepKaData H B) : ∀ g ∈ rangeFilter H Λ B,
    submoduleInProof_6 H B (LatticeSubmoduleCondition H B {i | H.wt i ∈ Λ}) (3 * (N + 1) ^ N) g := fun g ⟨a, w, b, ω, c, d⟩ => by
  classical
  obtain ⟨L, l1, l2Impl, rfl⟩ := xMemSpan (ι := Fin N → Option (Fin N)) (fun ω j => if u : ω (H.wt j) ∈ Set.range H.wt then some u.choose else none)
    (fun ω p ω' q e => LinearMap.pi_ext fun k z => by
      obtain ⟨j, f⟩ := σ.base.1 k
      have p' := (σ.rangeMembership p).1 _ ⟨j, rfl⟩
      have q' := (σ.rangeMembership q).1 _ ⟨j, rfl⟩
      have := congrFun e j
      simp only [dif_pos p', dif_pos q', Option.some.injEq] at this
      rw [← mul_one z, ← smul_eq_mul, Pi.single_smul, map_smul, map_smul, ← f, ← p'.choose_spec, ← q'.choose_spec, this]) c
  have k : ∀ L : List (subalgebraEnd_2 l), (∀ y ∈ L, y ∈ subalgebraEnd_3 H (· ∈ Λ)) → ∃ (g : FlipCondition N A) (w : diagonalFMembershipDiagonal l), ProjectiveVarietiesCondition H w g ∧ (∀ v, w v = L.prod v) ∧
      submoduleInProof_6 H B (LatticeSubmoduleCondition H B {i | H.wt i ∈ Λ}) (3 * L.length) g := fun L u => by
    induction L with
    | nil => exact ⟨1, _, reflInProof (one_mem (T H B)), fun _ => rfl, .tor (one_mem _)⟩
    | cons y L ih =>
      obtain ⟨g', w', b1Impl, b2Impl, b3Impl⟩ := ih fun y v => u y (List.mem_cons_of_mem _ v)
      obtain ⟨i, j, m, ν, c, h, rfl⟩ := u y List.mem_cons_self
      obtain ⟨m', _, c', u⟩ := γ.arithmeticActionIdentity_3 i j c.differentiableAtGtIntegral c.topInProof
      obtain ⟨b, p, q⟩ := γ.existsTwo c (by rwa [c.mEqMul, ← c'.mEqMul])
      have r : LatticeSubmoduleCondition H B {i | H.wt i ∈ Λ} i 1 := ⟨c.differentiableAtGtIntegral, h, one_mem _⟩
      have r' : LatticeSubmoduleCondition H B {i | H.wt i ∈ Λ} j b := ⟨c.valueNeZero_32, topMemRangeBound_2 c.topInProof h, p⟩
      exact ⟨_, _, q.mul b1Impl, fun v => by rw [AddEquiv.trans_apply, b2Impl]; rfl, (submoduleInProof_6.mul matrixEqZero_15 (N := 3)
        ⟨[(i, 1), (j, b), (i, 1)], le_rfl, by simp [r, r'], 1, one_mem _, by simp [mul_assoc]⟩ b3Impl).mono (by simp; omega) fun _ _ => id⟩
  obtain ⟨g0Impl, finsuppStrictBound, p, q, r⟩ := k L l2Impl
  obtain ⟨t, t1, rfl⟩ := (γ.map B.subtype).adjoinRootMaximalIdeal γ.two a r.G (fun s t z => b s t (by rwa [d, ← q])) p
  exact (r.mul matrixEqZero_15 (.tor t1)).mono (by simpa using l1) fun _ _ => id

end PureShimuraBounds.subalgebraInProof_2
