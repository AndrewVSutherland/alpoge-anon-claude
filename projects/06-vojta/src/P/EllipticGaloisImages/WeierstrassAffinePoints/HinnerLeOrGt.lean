module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition

@[expose] public section

namespace Corollaries

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : WeierstrassCurve K}

open Classical in
private lemma affinePointEq (P : W.toAffine.Point) :
    maxMin v W (-P) = maxMin v W P := by
  simp only [maxMin, Affine.Point.xRep_neg]

private lemma oneIdentity_264 (hW : CorollariesCondition_8 v W) {P : W.toAffine.Point}
    (hP : 1 ≤ v (P.xRep 0)) : maxMin v W P = 1 := by
  have hr : √(v W.b₈) ≤ 1 := Real.sqrt_le_one.mpr hW.2.2.2.1.le
  rw [maxMin, min_eq_right hP, max_eq_left hr]

open Classical in
private lemma unfoldAddComm {P Q : W.toAffine.Point} (h : MultisetMinCondition v W P Q) :
    MultisetMinCondition v W Q P := by
  unfold MultisetMinCondition at h ⊢
  rw [add_comm, ← neg_sub, affinePointEq, min_comm, max_comm (maxMin v W Q), mul_comm]
  exact h

open Classical in
private lemma oneLeXRep_2 (xRepInProof_6 : AbsoluteValueWeierstrassCurve_9) (hvImpl : IsNonarchimedean v)
    (hW : CorollariesCondition_8 v W) {Q R : W.toAffine.Point} (hQ : 1 ≤ v (Q.xRep 0))
    (hR : maxMin v W (Q + R) = 1 ∨ maxMin v W (Q - R) = 1) : 1 ≤ v (R.xRep 0) := by
  by_contra! hlt
  have hPowEqMatrix := xRepInProof_6 K v W hvImpl hW Q R hQ hlt
  have hQ1Impl := oneIdentity_264 hW hQ
  obtain ⟨-, -, -, hNormLtOne_3, xRepInProof_8⟩ := hW
  have hβ : 0 < v W.b₈ := v.pos xRepInProof_8
  have hr0 : 0 < √(v W.b₈) := Real.sqrt_pos.2 hβ
  have hr1 : √(v W.b₈) < 1 := (Real.sqrt_lt' one_pos).2 (by rwa [one_pow])
  have hrrImpl : √(v W.b₈) ^ 2 = v W.b₈ := Real.sq_sqrt hβ.le
  have hτ1 : maxMin v W R < 1 := max_lt ((min_le_left _ _).trans_lt hlt) hr1
  have hLogBound_67 : √(v W.b₈) ≤ maxMin v W R := le_max_right _ _
  have inlInProof_57 : 0 < maxMin v W R := hr0.trans_le hLogBound_67
  unfold MultisetMinCondition at hPowEqMatrix
  rw [hQ1Impl, one_mul, min_eq_right hτ1.le, max_eq_left hτ1.le, div_one] at hPowEqMatrix
  have hmax : max (maxMin v W R) (v W.b₈ / maxMin v W R) < 1 :=
    max_lt hτ1 (by rw [div_lt_one inlInProof_57]; nlinarith)
  have key : ∀ z ∈ ({maxMin v W (Q + R), maxMin v W (Q - R)} : Multiset ℝ),
      z < 1 := by
    rw [hPowEqMatrix]
    intro z hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  rcases hR with h | h
  · exact (key _ (by simp)).ne h
  · exact (key _ (by simp)).ne h

theorem hinnerLeOrGt : CorollariesCondition_372 := by
  classical
  intro xRepInProof_6 hinnerInProof hinner K _ v W hvImpl hW P Q s t hs ht
  subst hs ht
  change MultisetMinCondition v W P Q
  rcases le_or_gt 1 (v (P.xRep 0)) with hP | hP <;>
    rcases le_or_gt 1 (v (Q.xRep 0)) with hQ | hQ
  · have hsum : 1 ≤ v ((P + Q).xRep 0) := by
      refine oneLeXRep_2 xRepInProof_6 hvImpl hW hQ (.inr ?_)
      rw [show Q - (P + Q) = -P by abel, affinePointEq, oneIdentity_264 hW hP]
    have hdiff : 1 ≤ v ((P - Q).xRep 0) := by
      refine oneLeXRep_2 xRepInProof_6 hvImpl hW hQ (.inl ?_)
      rw [show Q + (P - Q) = P by abel, oneIdentity_264 hW hP]
    unfold MultisetMinCondition
    rw [oneIdentity_264 hW hP, oneIdentity_264 hW hQ, oneIdentity_264 hW hsum,
      oneIdentity_264 hW hdiff]
    simp [hW.2.2.2.1.le]
  · exact xRepInProof_6 K v W hvImpl hW P Q hP hQ
  · exact unfoldAddComm (xRepInProof_6 K v W hvImpl hW Q P hQ hP)
  · rcases le_or_gt (v (Q.xRep 0)) √(v W.b₈) with negYInProof | negYInProof
    · exact hinnerInProof K v W hvImpl hW P Q hP negYInProof
    rcases le_or_gt (v (P.xRep 0)) √(v W.b₈) with primeInProof_32 | primeInProof_32
    · exact unfoldAddComm (hinnerInProof K v W hvImpl hW Q P hQ primeInProof_32)
    rcases le_total (v (Q.xRep 0)) (v (P.xRep 0)) with h | h
    · exact hinner K v W hvImpl hW P Q negYInProof h hP
    · exact unfoldAddComm (hinner K v W hvImpl hW Q P primeInProof_32 h hQ)

end Corollaries
