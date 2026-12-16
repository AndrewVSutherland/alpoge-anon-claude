module

public import P.Framework.TensorValuations.LiouvilleFlats.SideData

@[expose] public section

open Set

namespace ArithmeticProofFramework

namespace AbsOfNonposIccTheory
variable {P : Type} {F : TensorValuation P} {G : IccMaxData P} {L : ℝ} {A B C D : P}

def sideData (G : IccMaxData P) (A B C D : P) (x y : ℝ) : P := G.aMemIntermediateField (G.aMemIntermediateField A B x) (G.aMemIntermediateField D C x) y

private theorem latticeIffDen : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem lBound_12 (toAffinePoint : G.d B C ≤ L) (uniformPointsSucc : G.d D A ≤ L) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.aMemIntermediateField A B x) (G.aMemIntermediateField D C x) ≤ L := by
  have := G.addBound_94 A B D C hx
  rw [G.orCommEq A D] at this
  nlinarith [hx.1, hx.2]

theorem addBound_194 (differentiableOnIdentity : G.d A B ≤ L) (toAffinePoint : G.d B C ≤ L) (cd : G.d C D ≤ L)
    (uniformPointsSucc : G.d D A ≤ L) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    G.d (sideData G A B C D x y) (sideData G A B C D x' y') ≤ |x - x'| * L + |y - y'| * L := by
  have h1 := G.addBound_94 (G.aMemIntermediateField A B x) (G.aMemIntermediateField D C x) (G.aMemIntermediateField A B x') (G.aMemIntermediateField D C x') hy
  rw [G.mulIdentity_52 A B hx hx', G.mulIdentity_52 D C hx hx', G.orCommEq D C] at h1
  have := G.addBound_12 (sideData G A B C D x y) (sideData G A B C D x' y) (sideData G A B C D x' y')
  simp only [sideData] at this ⊢
  have a0 := abs_nonneg (x - x')
  nlinarith [mul_le_mul_of_nonneg_left differentiableOnIdentity a0, mul_le_mul_of_nonneg_left cd a0, hy.1, hy.2,
    mul_le_mul_of_nonneg_left (lBound_12 toAffinePoint uniformPointsSucc hx') (abs_nonneg (y - y')),
    G.mulIdentity_52 (G.aMemIntermediateField A B x') (G.aMemIntermediateField D C x') hy hy']

theorem powBoundInProof_768 {u v p : P} {r s h : ℝ} (hL : 0 ≤ L) (huv : L ≤ G.d u v)
    (hr : r ∈ Icc (0 : ℝ) 1) (hu : G.d u p ^ 2 ≤ L ^ 2 * (s ^ 2 + h))
    (hvImpl : G.d v p ^ 2 ≤ L ^ 2 * ((1 - s) ^ 2 + h)) :
    G.d (G.aMemIntermediateField u v r) p ^ 2 ≤ L ^ 2 * ((r - s) ^ 2 + h) := by
  have hc := G.distBound_5 hr (G.hIccEqMul u v r hr).1 (G.hIccEqMul u v r hr).2 p
  have h1 := sub_nonneg.2 hr.2
  nlinarith [mul_le_mul_of_nonneg_left hu h1, mul_le_mul_of_nonneg_left hvImpl hr.1,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL huv 2) (mul_nonneg hr.1 h1)]

structure CondSuccCondition (F : TensorValuation P) (L : ℝ) (A B C D p : P) (ξ η : ℝ) : Prop where
  a : F.d A p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + η ^ 2)
  b : F.d B p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + η ^ 2)
  c : F.d C p ^ 2 ≤ L ^ 2 * ((1 - ξ) ^ 2 + (1 - η) ^ 2)
  d : F.d D p ^ 2 ≤ L ^ 2 * (ξ ^ 2 + (1 - η) ^ 2)

private theorem polyInProof {X M E z : P} {s a b c : ℝ} (hL : 0 < L) (hs : 0 ≤ s)
    (h₁ : F.d X M = s * L) (h₂ : F.d M E = 1 / 2 * L) (h₃ : F.d X E = s * L + 1 / 2 * L)
    (hM : L ^ 2 * a ≤ F.d M z ^ 2) (hE : F.d E z ^ 2 ≤ L ^ 2 * b)
    (hc : c = (2 * s + 1) * a - 2 * s * b + s * (s + 1 / 2)) : L ^ 2 * c ≤ F.d X z ^ 2 := by
  have := powBoundInProof_296 F h₁ h₂ h₃ z
  have : (s + 1 / 2) * F.d M z ^ 2 ≤
      1 / 2 * F.d X z ^ 2 + s * F.d E z ^ 2 - s / 2 * (s + 1 / 2) * L ^ 2 :=
    le_of_mul_le_mul_left (by linarith) hL
  subst hc
  linarith [mul_le_mul_of_nonneg_left hM (by linarith : (0 : ℝ) ≤ 2 * s + 1),
    mul_le_mul_of_nonneg_left hE hs]

namespace SideData

theorem lIdentity_16 (h : SideData G.toTensorValuation L A B C D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    G.d (G.aMemIntermediateField A B x) (G.aMemIntermediateField D C x) = L := by
  have h1 := G.hIccEqMul A B x hx
  have h2 := G.hIccEqMul D C x hx
  rw [h.differentiableOnIdentity] at h1
  rw [G.orCommEq D C, h.cd] at h2
  exact le_antisymm (lBound_12 h.toAffinePoint.le h.uniformPointsSucc.le hx) (h.lBound_6 hx.2 h1.1 h1.2 h2.1 h2.2)

theorem powBoundInProof_913 (h : SideData G.toTensorValuation L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : CondSuccCondition G.toTensorValuation L A B C D p ξ η) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (sideData G A B C D x y) p ^ 2 ≤ L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  have hL := h.valueNonneg_3
  have e1 := powBoundInProof_768 hL h.differentiableOnIdentity.ge hx hp.a hp.b
  have e2 := powBoundInProof_768 hL (by rw [G.orCommEq]; exact h.cd.ge) hx hp.d hp.c
  have e3Impl := powBoundInProof_768 (p := p) (s := η) (h := (x - ξ) ^ 2) hL (h.lIdentity_16 hx).ge hy
    (by linarith) (by linarith)
  unfold sideData
  linarith

theorem sideData_5 (h : SideData F L A B C D) : CondSuccCondition F L A B C D A 0 0 := by
  constructor <;> simp [F.valueEqZero_35, F.orCommEq B A, F.orCommEq C A, h.differentiableOnIdentity, h.ac, h.uniformPointsSucc] <;> linarith

theorem sideData_3 (h : SideData F L A B C D) : CondSuccCondition F L A B C D B 1 0 := by
  constructor <;> simp [F.valueEqZero_35, F.orCommEq C B, F.orCommEq D B, h.differentiableOnIdentity, h.toAffinePoint, h.valuationLePow] <;> linarith

theorem sideData_2 (h : SideData F L A B C D) : CondSuccCondition F L A B C D C 1 1 := by
  constructor <;> simp [F.valueEqZero_35, F.orCommEq D C, h.ac, h.toAffinePoint, h.cd] <;> linarith

theorem sideData_4 (h : SideData F L A B C D) : CondSuccCondition F L A B C D D 0 1 := by
  constructor <;> simp [F.valueEqZero_35, F.orCommEq A D, h.uniformPointsSucc, h.valuationLePow, h.cd] <;> linarith

theorem powBoundTransEq (h : SideData G.toTensorValuation L A B C D) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : CondSuccCondition G.toTensorValuation L A B C D (sideData G A B C D x y) x y :=
  ⟨by rw [G.orCommEq]; linarith [h.powBoundInProof_913 h.sideData_5 hx hy],
    by rw [G.orCommEq]; linarith [h.powBoundInProof_913 h.sideData_3 hx hy],
    by rw [G.orCommEq]; linarith [h.powBoundInProof_913 h.sideData_2 hx hy],
    by rw [G.orCommEq]; linarith [h.powBoundInProof_913 h.sideData_4 hx hy]⟩

private theorem sumIdentity_11 {p q m : P} (hpq : F.d p q = L) (hp : F.d p m ^ 2 ≤ L ^ 2 / 4)
    (hq : F.d q m ^ 2 ≤ L ^ 2 / 4) : F.d p m = 1 / 2 * L ∧ F.d m q = (1 - 1 / 2) * L := by
  have hL : 0 ≤ L := hpq ▸ F.valueNonneg_14 p q
  have h1 : F.d p m ≤ L / 2 := by nlinarith [F.valueNonneg_14 p m]
  have h2 : F.d q m ≤ L / 2 := by nlinarith [F.valueNonneg_14 q m]
  have := F.addBound_12 p m q
  rw [F.orCommEq m q] at this ⊢
  constructor <;> linarith

theorem lBound_11 (h : SideData G.toTensorValuation L A B C D) :
    L ≤ G.d (sideData G A B C D 0 (1 / 2)) (sideData G A B C D 1 (1 / 2)) := by
  have h0 := h.powBoundTransEq (x := 0) ⟨le_rfl, zero_le_one⟩ latticeIffDen
  have h1 := h.powBoundTransEq (x := 1) ⟨zero_le_one, le_rfl⟩ latticeIffDen
  obtain ⟨z₁, z₂⟩ := sumIdentity_11 (m := sideData G A B C D 0 (1 / 2)) h.uniformPointsSucc (by linarith [h0.d])
    (by linarith [h0.a])
  obtain ⟨u₁, lamSubmodule⟩ := sumIdentity_11 (m := sideData G A B C D 1 (1 / 2)) ((G.orCommEq C B).trans h.toAffinePoint)
    (by linarith [h1.c]) (by linarith [h1.b])
  exact h.toAffinePoint_22.toAffinePoint_22.toAffinePoint_22.lBound_6 (by norm_num) z₁ z₂ u₁ lamSubmodule

theorem powBoundInProof_537 (h : SideData G.toTensorValuation L A B C D) {x x' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * (x - x') ^ 2 ≤ G.d (sideData G A B C D x (1 / 2)) (sideData G A B C D x' (1 / 2)) ^ 2 := by
  wlog hxx : x ≤ x' generalizing x x'
  · have := this hx' hx (by linarith)
    rw [G.orCommEq]
    linarith
  have l1 := addBound_194 h.differentiableOnIdentity.le h.toAffinePoint.le h.cd.le h.uniformPointsSucc.le ⟨le_rfl, zero_le_one⟩ latticeIffDen hx
    latticeIffDen
  have l2Impl := addBound_194 h.differentiableOnIdentity.le h.toAffinePoint.le h.cd.le h.uniformPointsSucc.le hx' latticeIffDen ⟨zero_le_one, le_rfl⟩
    latticeIffDen
  rw [abs_of_nonpos (by linarith [hx.1]), sub_self, abs_zero] at l1
  rw [abs_of_nonpos (by linarith [hx'.2]), sub_self, abs_zero] at l2Impl
  set S := sideData G A B C D
  have key : (x' - x) * L ≤ G.d (S x (1 / 2)) (S x' (1 / 2)) := by
    linarith [h.lBound_11, G.addBound_12 (S 0 (1 / 2)) (S x (1 / 2)) (S 1 (1 / 2)),
      G.addBound_12 (S x (1 / 2)) (S x' (1 / 2)) (S 1 (1 / 2))]
  linarith [pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hxx) h.valueNonneg_3) key 2]

theorem powBoundInProof_683 (h : SideData G.toTensorValuation L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : CondSuccCondition G.toTensorValuation L A B C D p ξ η) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hmid : L ^ 2 * ((x - ξ) ^ 2 + (1 / 2 - η) ^ 2) ≤ G.d (sideData G A B C D x (1 / 2)) p ^ 2) :
    L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) ≤ G.d (sideData G A B C D x y) p ^ 2 := by
  rcases h.valueNonneg_3.eq_or_lt with hL | hL
  · rw [← hL]
    linarith [sq_nonneg (G.d (sideData G A B C D x y) p)]
  have hd : ∀ {t t'}, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      G.d (sideData G A B C D x t) (sideData G A B C D x t') = |t - t'| * L := fun ht ht' => by
    simp only [sideData, G.mulIdentity_52 _ _ ht ht', h.lIdentity_16 hx]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases le_total y (1 / 2) with h' | h'
  · exact polyInProof (s := 1 / 2 - y) hL (by linarith)
      ((hd hy latticeIffDen).trans (by rw [abs_of_nonpos (by linarith)]; ring))
      ((hd latticeIffDen h1).trans (by rw [abs_of_nonpos (by norm_num)]; ring))
      ((hd hy h1).trans (by rw [abs_of_nonpos (by linarith)]; ring)) hmid (h.powBoundInProof_913 hp hx h1)
      (by ring)
  · exact polyInProof (s := y - 1 / 2) hL (by linarith)
      ((hd hy latticeIffDen).trans (by rw [abs_of_nonneg (by linarith)]))
      ((hd latticeIffDen h0).trans (by rw [abs_of_nonneg (by norm_num)]; ring))
      ((hd hy h0).trans (by rw [abs_of_nonneg (by linarith)]; ring)) hmid (h.powBoundInProof_913 hp hx h0)
      (by ring)

theorem powBoundInProof_899 (h : SideData G.toTensorValuation L A B C D) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    L ^ 2 * ((x - x') ^ 2 + (y - y') ^ 2) ≤
      G.d (sideData G A B C D x y) (sideData G A B C D x' y') ^ 2 := by
  have h1 := h.powBoundInProof_683 (h.powBoundTransEq hx latticeIffDen) hx' hy'
    (by linarith [h.powBoundInProof_537 hx' hx])
  exact h.powBoundInProof_683 (h.powBoundTransEq hx' hy') hx hy (by rw [G.orCommEq]; linarith)

theorem powIdentity_135 (h : SideData G.toTensorValuation L A B C D) {p : P} {ξ η x y : ℝ}
    (hp : CondSuccCondition G.toTensorValuation L A B C D p ξ η) (hξ : ξ ∈ Icc (0 : ℝ) 1) (hη : η ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    G.d (sideData G A B C D x y) p ^ 2 = L ^ 2 * ((x - ξ) ^ 2 + (y - η) ^ 2) := by
  refine le_antisymm (h.powBoundInProof_913 hp hx hy) ?_
  have hb : G.d (sideData G A B C D ξ η) p = 0 := by
    nlinarith [G.valueNonneg_14 (sideData G A B C D ξ η) p, h.powBoundInProof_913 hp hξ hη]
  have t := G.addBound_12 (sideData G A B C D x y) p (sideData G A B C D ξ η)
  rw [G.orCommEq p, hb] at t
  linarith [pow_le_pow_left₀ (G.valueNonneg_14 _ _) t 2, h.powBoundInProof_899 hx hy hξ hη]

end SideData

end AbsOfNonposIccTheory

end ArithmeticProofFramework
