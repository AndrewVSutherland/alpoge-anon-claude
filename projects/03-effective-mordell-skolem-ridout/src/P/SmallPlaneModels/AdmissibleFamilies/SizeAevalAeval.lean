module
public import P.SmallPlaneModels.AdmissibleFamilies.AevalAevalPoly

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm NumberField Polynomial
open scoped Polynomial.Bivariate

namespace SizeMaxSizeCondition

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K} {n : ℕ}
  {w w' : K}

theorem aevalIff : SizeMaxSizeCondition F J x y n 0 :=
  ⟨0, 1, by simp, by simp, by simp, by simp⟩

theorem ackMembership : SizeMaxSizeCondition F J x y n 1 :=
  ⟨1, 1, by simp, by simp, by simp, by simp⟩

theorem eval {P : F[X][Y]} (hP : (sizeMax F J).finsuppEqAdd.size P ≤ n) :
    SizeMaxSizeCondition F J x y n (aevalAeval x y P) :=
  ⟨P, 1, hP, by simp, by simp, by simp⟩

theorem const {c : F} (hc : (sizeMax F J).size c ≤ n) : SizeMaxSizeCondition F J x y n (algebraMap F K c) := by
  refine ⟨C (C c), 1, ?_, by simp, by simp, by simp⟩
  exact ((sizeMax F J).starRingEndEqPadicAlgCl.sizeBound_12 (C c)).trans (((sizeMax F J).sizeBound_12 c).trans hc)

theorem natCast {N : ℕ} (hN : N ≤ n) : SizeMaxSizeCondition F J x y n (N : K) := by
  have := const (x := x) (y := y) (K := K) (J := J) (((sizeMax F J).sizeLeN_2 N).trans hN)
  rwa [map_natCast] at this

theorem existsCharZeroIsAlgClosed (h : SizeMaxSizeCondition F J x y n w) : SizeMaxSizeCondition F J x y n (-w) := by
  obtain ⟨P, Q, hP, hQ, hAevalGtElim, hw⟩ := h
  refine ⟨-P, Q, by rwa [ProjectiveVarietiesCondition_2.sizeIdentity_2], hQ, hAevalGtElim, ?_⟩
  rw [map_neg, ← hw, neg_mul]

theorem fderivIdentity (h : SizeMaxSizeCondition F J x y n w) : SizeMaxSizeCondition F J x y n w⁻¹ := by
  by_cases hw0 : w = 0
  · rw [hw0, inv_zero]
    exact aevalIff
  · obtain ⟨P, Q, hP, hQ, hAevalGtElim, hw⟩ := h
    have hP0 : aevalAeval x y P ≠ 0 := hw ▸ mul_ne_zero hw0 hAevalGtElim
    exact ⟨Q, P, hQ, hP, hP0, by rw [← hw, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]⟩

private theorem hPHQ_2 {m m' : ℕ} (h : SizeMaxSizeCondition F J x y m w) (h' : SizeMaxSizeCondition F J x y m' w') :
    SizeMaxSizeCondition F J x y (m + m' + 1) (w + w') := by
  obtain ⟨P, Q, hP, hQ, hAevalGtElim, hw⟩ := h
  obtain ⟨P', Q', hP', hQ', hAevalAevalDistinct, hw'⟩ := h'
  refine ⟨P * Q' + P' * Q, Q * Q', ?_, ?_, ?_, ?_⟩
  · have h0 : (sizeMax F J).finsuppEqAdd.size (P * Q' + P' * Q) ≤
        max ((sizeMax F J).finsuppEqAdd.size (P * Q')) ((sizeMax F J).finsuppEqAdd.size (P' * Q)) + 1 :=
      (sizeMax F J).starRingEndEqPadicAlgCl.sizeLeMax_2 _ _
    have h1 := (sizeMax F J).finsuppEqAdd.sizeIdentity P Q'
    have h2 := (sizeMax F J).finsuppEqAdd.sizeIdentity P' Q
    omega
  · have := (sizeMax F J).finsuppEqAdd.sizeIdentity Q Q'
    omega
  · rw [map_mul]
    exact mul_ne_zero hAevalGtElim hAevalAevalDistinct
  · rw [map_add, map_mul, map_mul, map_mul, ← hw, ← hw']
    ring

private theorem mulIdentity_280 {m m' : ℕ} (h : SizeMaxSizeCondition F J x y m w) (h' : SizeMaxSizeCondition F J x y m' w') :
    SizeMaxSizeCondition F J x y (m + m') (w * w') := by
  obtain ⟨P, Q, hP, hQ, hAevalGtElim, hw⟩ := h
  obtain ⟨P', Q', hP', hQ', hAevalAevalDistinct, hw'⟩ := h'
  refine ⟨P * P', Q * Q', ?_, ?_, ?_, ?_⟩
  · exact ((sizeMax F J).finsuppEqAdd.sizeIdentity P P').trans (by omega)
  · exact ((sizeMax F J).finsuppEqAdd.sizeIdentity Q Q').trans (by omega)
  · rw [map_mul]
    exact mul_ne_zero hAevalGtElim hAevalAevalDistinct
  · rw [map_mul, map_mul, ← hw, ← hw']
    ring

private theorem zeroMulPowZero {m : ℕ} (h : SizeMaxSizeCondition F J x y m w) (k : ℕ) :
    SizeMaxSizeCondition F J x y (k * m) (w ^ k) := by
  induction k with
  | zero =>
    rw [zero_mul, pow_zero]
    exact ackMembership
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact mulIdentity_280 ih h

private theorem aevalEqSum_3 {β : Type*} {m : ℕ} (s : Finset β) {u : β → K} :
    (∀ a ∈ s, SizeMaxSizeCondition F J x y m (u a)) → SizeMaxSizeCondition F J x y (s.card * (m + 1)) (∑ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.card_empty, zero_mul, Finset.sum_empty]
    exact aevalIff
  | @insert a s ha ih =>
    intro hu
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    refine (hPHQ_2 (hu a (Finset.mem_insert_self a s)) (ih fun c hc => hu c (Finset.mem_insert_of_mem hc))).mono ?_
    exact Nat.le_of_eq (by ring)

private theorem inlConditionMemPow {β : Type*} {m : ℕ} (s : Finset β) {u : β → K} :
    (∀ a ∈ s, SizeMaxSizeCondition F J x y m (u a)) → SizeMaxSizeCondition F J x y (s.card * m) (∏ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.card_empty, zero_mul, Finset.prod_empty]
    exact ackMembership
  | @insert a s ha ih =>
    intro hu
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine (mulIdentity_280 (hu a (Finset.mem_insert_self a s)) (ih fun c hc => hu c (Finset.mem_insert_of_mem hc))).mono ?_
    exact Nat.le_of_eq (by ring)

variable {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ} {α : Type*}
include hG

private theorem aLeC {m : ℕ} (hm : m ≤ (G^[i] b + 2) ^ 2) : m ≤ G^[i + 1] b :=
  hm.trans (hG.powBoundInProof_33 (x := G^[i] b + 2) (y := 2) le_rfl (by omega))

theorem up {j : ℕ} (h : SizeMaxSizeCondition F J x y (G^[i] b) w) (hij : i ≤ j) :
    SizeMaxSizeCondition F J x y (G^[j] b) w :=
  h.mono (hG.powLeSize hij le_rfl)

theorem left : SizeMaxSizeCondition F J x y (G^[i + 1] b) x := by
  refine ⟨C X, 1, ?_, by simp, by simp, by rw [map_one, mul_one, aevalAeval_X]⟩
  exact ((sizeMax F J).starRingEndEqPadicAlgCl.sizeBound_12 X).trans ((sizeMax F J).sizeLeOne.trans hG.logBound_2)

theorem right : SizeMaxSizeCondition F J x y (G^[i + 1] b) y := by
  refine ⟨X, 1, ?_, by simp, by simp, by rw [map_one, mul_one, aevalAeval_Y]⟩
  exact (sizeMax F J).starRingEndEqPadicAlgCl.sizeLeOne.trans hG.logBound_2

theorem add (h : SizeMaxSizeCondition F J x y (G^[i] b) w) (h' : SizeMaxSizeCondition F J x y (G^[i] b) w') :
    SizeMaxSizeCondition F J x y (G^[i + 1] b) (w + w') :=
  (hPHQ_2 h h').mono (aLeC hG (by nlinarith))

theorem intermediateFieldGt (h : SizeMaxSizeCondition F J x y (G^[i] b) w) (h' : SizeMaxSizeCondition F J x y (G^[i] b) w') :
    SizeMaxSizeCondition F J x y (G^[i + 1] b) (w - w') := by
  rw [sub_eq_add_neg]
  exact add hG h h'.existsCharZeroIsAlgClosed

theorem mul (h : SizeMaxSizeCondition F J x y (G^[i] b) w) (h' : SizeMaxSizeCondition F J x y (G^[i] b) w') :
    SizeMaxSizeCondition F J x y (G^[i + 1] b) (w * w') :=
  (mulIdentity_280 h h').mono (hG.add_memInProof le_rfl le_rfl)

theorem evalLePow (h : SizeMaxSizeCondition F J x y (G^[i] b) w) (h' : SizeMaxSizeCondition F J x y (G^[i] b) w') :
    SizeMaxSizeCondition F J x y (G^[i + 1] b) (w / w') := by
  rw [div_eq_mul_inv]
  exact mul hG h h'.fderivIdentity

theorem smul {c : F} (h : SizeMaxSizeCondition F J x y (G^[i] b) w) (hc : (sizeMax F J).size c ≤ G^[i] b) :
    SizeMaxSizeCondition F J x y (G^[i + 1] b) (c • w) := by
  rw [Algebra.smul_def]
  exact mul hG (const hc) h

theorem pow {k : ℕ} (h : SizeMaxSizeCondition F J x y (G^[i] b) w) (hk : k ≤ G^[i] b) :
    SizeMaxSizeCondition F J x y (G^[i + 1] b) (w ^ k) :=
  (zeroMulPowZero h k).mono (hG.mulLeMax hk le_rfl)

theorem mprInProof {s : Finset α} {u : α → K} (hs : s.card ≤ G^[i] b)
    (hu : ∀ a ∈ s, SizeMaxSizeCondition F J x y (G^[i] b) (u a)) :
    SizeMaxSizeCondition F J x y (G^[i + 1] b) (∑ a ∈ s, u a) :=
  (aevalEqSum_3 s hu).mono (aLeC hG (by nlinarith [Nat.mul_le_mul_right (G^[i] b + 1) hs]))

theorem inlMemInr {s : Finset α} {u : α → K} (hs : s.card ≤ G^[i] b)
    (hu : ∀ a ∈ s, SizeMaxSizeCondition F J x y (G^[i] b) (u a)) :
    SizeMaxSizeCondition F J x y (G^[i + 1] b) (∏ a ∈ s, u a) :=
  (inlConditionMemPow s hu).mono (hG.mulLeMax hs le_rfl)

theorem cardIdentity_34 [Fintype α] {c : α → F} {u : α → K} (hα : Nat.card α ≤ G^[i] b)
    (hc : ∀ a, (sizeMax F J).size (c a) ≤ G^[i] b) (hu : ∀ a, SizeMaxSizeCondition F J x y (G^[i] b) (u a)) :
    SizeMaxSizeCondition F J x y (G^[i + 2] b) (∑ a, c a • u a) :=
  mprInProof hG (i := i + 1) (hG.up (hG.univLePow hα) (by omega)) fun a _ => smul hG (hu a) (hc a)

end SizeMaxSizeCondition

end Arithmetic.CurveReduction
