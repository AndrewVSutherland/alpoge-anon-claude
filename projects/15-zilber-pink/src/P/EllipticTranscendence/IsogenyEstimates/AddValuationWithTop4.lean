import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleCharZeroCondition
import P.EllipticTranscendence.IsogenyEstimates.SubmodulePointSubmodule
import P.EllipticTranscendence.IsogenyEstimates.SubmodulePointSubmodule2
import P.EllipticTranscendence.IsogenyEstimates.WithTopRecTopCoe

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsogenyEstimates.C.MaxSynthPendingDepthToValuationTheory
open Polynomial WeierstrassCurve.Affine


variable {submoduleInProof : Type} [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof]

theorem castAddBaseVar (a : WithTop ℤ) : a = ⊤ ∨ ∃ n : ℤ, a = (n : WithTop ℤ) := by
  induction a using WithTop.recTopCoe with
  | top => exact Or.inl rfl
  | coe n => exact Or.inr ⟨n, rfl⟩

theorem aIdentity_133 {a b c : WithTop ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 0) : a = 0 ∧ b = 0 := by
  rcases castAddBaseVar a with rfl | ⟨a, rfl⟩
  · simp at h
  rcases castAddBaseVar b with rfl | ⟨b, rfl⟩
  · simp at h
  rcases castAddBaseVar c with rfl | ⟨c, rfl⟩
  · simp at h
  have h' : a + b + c = 0 := by exact_mod_cast h
  have ha' : 0 ≤ a := by exact_mod_cast ha
  have hb' : 0 ≤ b := by exact_mod_cast hb
  have hc' : 0 ≤ c := by exact_mod_cast hc
  constructor
  · have : a = 0 := by omega
    simp [this]
  · have : b = 0 := by omega
    simp [this]

theorem submoduleNonneg_9 (w : AddValuation submoduleInProof (WithTop ℤ)) (n : ℕ) : 0 ≤ w (n : submoduleInProof) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact AddValuation.map_le_add w ih (by simp)

theorem pointSubmoduleIdentity {l : submoduleInProof} (P : (weierstrassCurveSubmodule l).toAffine.Point) : pointSubmodule (-P) = pointSubmodule P := by
  cases P with
  | zero => rfl
  | some x y h => rfl

theorem pointSubmoduleEqZero_2 {l : submoduleInProof} : pointSubmodule (0 : (weierstrassCurveSubmodule l).toAffine.Point) = 0 := rfl

theorem pIdentity_51 {l : submoduleInProof} (hl : l ≠ 0) (P : (weierstrassCurveSubmodule l).toAffine.Point) (hP : P ≠ 0)
    (hx : pointSubmodule P = 0) : P = toAffinePoint_6 l hl := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    simp only [pointSubmodule] at hx
    subst hx
    have heq := h.1
    rw [equation_iff] at heq
    simp [weierstrassCurveSubmodule] at heq
    subst heq
    rfl

theorem unfoldPointEq {l : submoduleInProof} (hl : l ≠ 0) : -(toAffinePoint_6 l hl) = toAffinePoint_6 l hl := by
  unfold toAffinePoint_6
  rw [Point.neg_some]
  simp [negY, weierstrassCurveSubmodule]

theorem valueEqZero_670 {l : submoduleInProof} (hl : l ≠ 0) : 2 • (toAffinePoint_6 l hl) = 0 := by
  calc 2 • (toAffinePoint_6 l hl) = toAffinePoint_6 l hl + toAffinePoint_6 l hl := two_nsmul _
    _ = toAffinePoint_6 l hl + -(toAffinePoint_6 l hl) := by rw [unfoldPointEq]
    _ = 0 := add_neg_cancel _

theorem pointSubmoduleEqZero_3 {l : submoduleInProof} (hl : l ≠ 0) : pointSubmodule (toAffinePoint_6 l hl) = 0 := rfl

theorem valueEqZero_36 (hC3 : SubmoduleCharZeroCondition_3) {l : submoduleInProof} (hl : l ≠ 0) (hl1Impl : l ≠ 1) (w : AddValuation submoduleInProof (WithTop ℤ))
    (hwl : 0 < w l) (n : ℕ) (hn : 0 < n) (hwn : w (n : submoduleInProof) = 0)
    (T : (weierstrassCurveSubmodule l).toAffine.Point) (hT : n • T = 0) (hT0Impl : T ≠ 0) : 0 ≤ w (pointSubmodule T) := by
  have h := hC3 submoduleInProof (Multiplicative (WithTop ℤ)ᵒᵈ) (AddValuation.toValuation w) l hl hl1Impl T n hn hT hT0Impl
  have e1 : ∀ x, AddValuation.toValuation w x = Multiplicative.ofAdd (OrderDual.toDual (w x)) :=
    fun x => rfl
  rw [e1, e1, e1, hwn] at h
  have h1 : Multiplicative.ofAdd (OrderDual.toDual (0 : WithTop ℤ)) = 1 := rfl
  rw [h1, one_pow, mul_one] at h
  have h2 : Multiplicative.ofAdd (OrderDual.toDual (w l)) ≤ 1 := by
    rw [← h1, Multiplicative.ofAdd_le, OrderDual.toDual_le_toDual]
    exact hwl.le
  rw [max_eq_left h2, ← h1, Multiplicative.ofAdd_le, OrderDual.toDual_le_toDual] at h
  exact h

theorem withTopLeAdd {a b : ℤ} {X Y : WithTop ℤ} (h1 : (a : WithTop ℤ) ≤ X) (h2 : (b : WithTop ℤ) ≤ Y) :
    ((a + b : ℤ) : WithTop ℤ) ≤ X + Y := by
  rw [WithTop.coe_add]; exact add_le_add h1 h2

theorem withTopLeX {t : ℤ} {X : WithTop ℤ} (h : (t : WithTop ℤ) < X) : ((t + 1 : ℤ) : WithTop ℤ) ≤ X := by
  rcases castAddBaseVar X with rfl | ⟨m, rfl⟩
  · exact le_top
  · have : t < m := by exact_mod_cast h
    exact_mod_cast (by omega : t + 1 ≤ m)

theorem withTopLeX_3 {X : WithTop ℤ} (h0 : 0 ≤ X) (h1 : X ≠ 0) : ((1 : ℤ) : WithTop ℤ) ≤ X := by
  rcases castAddBaseVar X with rfl | ⟨m, rfl⟩
  · exact le_top
  · have a : 0 ≤ m := by exact_mod_cast h0
    have b : m ≠ 0 := fun h => h1 (by rw [h]; rfl)
    exact_mod_cast (by omega : 1 ≤ m)

theorem xEqT_2 {t : ℤ} {X Y : WithTop ℤ} (h1 : (t : WithTop ℤ) ≤ X) (h2 : (t : WithTop ℤ) ≤ Y)
    (h : X + Y = ((2 * t : ℤ) : WithTop ℤ)) : X = t := by
  rcases castAddBaseVar X with rfl | ⟨a, rfl⟩
  · exact absurd (h.symm.trans (top_add Y)) WithTop.coe_ne_top
  rcases castAddBaseVar Y with rfl | ⟨b, rfl⟩
  · exact absurd (h.symm.trans (add_top _)) WithTop.coe_ne_top
  have h' : a + b = 2 * t := by exact_mod_cast h
  have h1Impl : t ≤ a := by exact_mod_cast h1
  have h2' : t ≤ b := by exact_mod_cast h2
  have : a = t := by omega
  rw [this]

structure UltrafilterTendstoTendstoCharZero (l : submoduleInProof) (w : AddValuation submoduleInProof (WithTop ℤ)) (n : ℕ) : Prop where
  hl : l ≠ 0
  hl1Impl : l ≠ 1
  hC3 : SubmoduleCharZeroCondition_3
  hwl : 0 < w l
  hn : 0 < n
  hwn : w (n : submoduleInProof) = 0
  hw2Impl : w (2 : submoduleInProof) = 0
  he0 : n • toAffinePoint_6 l hl = 0

section Main
variable {l : submoduleInProof} {w : AddValuation submoduleInProof (WithTop ℤ)} {n : ℕ}

theorem UltrafilterTendstoTendstoCharZero.valueNonneg_3 (hS : UltrafilterTendstoTendstoCharZero l w n) {P : (weierstrassCurveSubmodule l).toAffine.Point} (hP : n • P = 0)
    (hP0 : P ≠ 0) : 0 ≤ w (pointSubmodule P) :=
  valueEqZero_36 hS.hC3 hS.hl hS.hl1Impl w hS.hwl n hS.hn hS.hwn P hP hP0

theorem UltrafilterTendstoTendstoCharZero.submoduleInProof_20 (hS : UltrafilterTendstoTendstoCharZero l w n) : w (4 : submoduleInProof) = 0 := by
  have : (4 : submoduleInProof) = 2 * 2 := by norm_num
  rw [this, AddValuation.map_mul, hS.hw2Impl, add_zero]

theorem UltrafilterTendstoTendstoCharZero.arrIdentityEqZero (hS : UltrafilterTendstoTendstoCharZero l w n) : w (arrIdentity l) = 0 := by
  have h : w (1 + l) = 0 := by
    rw [AddValuation.map_add_eq_of_lt_left w (by rw [AddValuation.map_one]; exact hS.hwl),
      AddValuation.map_one]
  rw [arrIdentity, AddValuation.map_neg, h]

theorem subIdentity_235 {x : submoduleInProof} (hx : w x < w l) : w (x - l) = w x := by
  rw [sub_eq_add_neg]
  exact AddValuation.map_add_eq_of_lt_left w (by rwa [AddValuation.map_neg])

theorem UltrafilterTendstoTendstoCharZero.pNeZero_3 (hS : UltrafilterTendstoTendstoCharZero l w n) {P : (weierstrassCurveSubmodule l).toAffine.Point} {t : ℤ}
    (h : w (pointSubmodule P) = (t : WithTop ℤ)) : P ≠ 0 := by
  rintro rfl
  rw [pointSubmoduleEqZero_2, AddValuation.map_zero] at h
  exact WithTop.top_ne_coe h

theorem pointSubmoduleIdentity_27 (hS : UltrafilterTendstoTendstoCharZero l w n) {P Q : (weierstrassCurveSubmodule l).toAffine.Point} (hP : n • P = 0)
    (hQ : n • Q = 0) (hP0 : P ≠ 0) (hAevalGtElim : Q ≠ 0) (hwP : w (pointSubmodule P) = 0) (hSubalgebraEqLog : w (pointSubmodule Q) = 0)
    (hPQ : P ≠ Q) (hPDistinct_2 : P ≠ -Q) : w (pointSubmodule (P + Q)) = 0 ∧ w (pointSubmodule (P - Q)) = 0 := by
  have h := (submoduleFoldr_2 submoduleInProof l hS.hl hS.hl1Impl P Q hP0 hAevalGtElim hPQ hPDistinct_2).1
  have hs : 0 ≤ w (pointSubmodule P - pointSubmodule Q) := AddValuation.map_le_sub w (by rw [hwP]) (by rw [hSubalgebraEqLog])
  have hpq : w (pointSubmodule P * pointSubmodule Q) = 0 := by rw [AddValuation.map_mul, hwP, hSubalgebraEqLog, add_zero]
  have hr : w (pointSubmodule P * pointSubmodule Q - l) = 0 := by
    rw [subIdentity_235 (by rw [hpq]; exact hS.hwl), hpq]
  have h2 := congrArg w h
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hr,
    smul_zero] at h2
  have hA : P + Q ≠ 0 := fun h0 => hPDistinct_2 (eq_neg_of_add_eq_zero_left h0)
  have hB : P - Q ≠ 0 := sub_ne_zero.mpr hPQ
  exact aIdentity_133 (hS.valueNonneg_3 (by rw [nsmul_add, hP, hQ, add_zero]) hA)
    (hS.valueNonneg_3 (by rw [nsmul_sub, hP, hQ, sub_zero]) hB) (nsmul_nonneg hs 2) h2

theorem pointSubmoduleEqZero_5 (hS : UltrafilterTendstoTendstoCharZero l w n) {P : (weierstrassCurveSubmodule l).toAffine.Point} (hP : n • P = 0) (hP0 : P ≠ 0)
    (hValueNeZero_24 : 2 • P ≠ 0) (hwP : w (pointSubmodule P) = 0) : w (pointSubmodule (2 • P)) = 0 := by
  obtain ⟨hf, hx⟩ := submoduleTwoNsmul submoduleInProof l hS.hl hS.hl1Impl P hP0 hValueNeZero_24
  have hfe : (f l).eval (pointSubmodule P) = pointSubmodule P * (pointSubmodule P - 1) * (pointSubmodule P - l) := by simp [f]
  have h4 : (4 : submoduleInProof) * (f l).eval (pointSubmodule P) ≠ 0 := mul_ne_zero (by norm_num) hf
  have hx2 : pointSubmodule (2 • P) * (4 * (f l).eval (pointSubmodule P)) = (pointSubmodule P ^ 2 - l) ^ 2 := by
    rw [hx, div_mul_cancel₀ _ h4]
  have hpq : w (pointSubmodule P ^ 2) = 0 := by rw [AddValuation.map_pow, hwP, smul_zero]
  have hr : w (pointSubmodule P ^ 2 - l) = 0 := by rw [subIdentity_235 (by rw [hpq]; exact hS.hwl), hpq]
  have hxl : w (pointSubmodule P - l) = 0 := by rw [subIdentity_235 (by rw [hwP]; exact hS.hwl), hwP]
  have hx1 : 0 ≤ w (pointSubmodule P - 1) :=
    AddValuation.map_le_sub w (by rw [hwP]) (by rw [AddValuation.map_one])
  have hfnImpl : 0 ≤ w (4 * (f l).eval (pointSubmodule P)) := by
    rw [hfe, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hS.submoduleInProof_20, hwP, hxl]
    simpa using hx1
  have h2 := congrArg w hx2
  rw [AddValuation.map_mul, AddValuation.map_pow, hr, smul_zero] at h2
  have h3 : w (pointSubmodule (2 • P)) + w (4 * (f l).eval (pointSubmodule P)) + 0 = 0 := by rw [add_zero]; exact h2
  exact (aIdentity_133 (hS.valueNonneg_3 (by rw [smul_comm, hP, smul_zero]) hValueNeZero_24) hfnImpl le_rfl h3).1

def PointSubmoduleCondition (n : ℕ) (w : AddValuation submoduleInProof (WithTop ℤ)) (P : (weierstrassCurveSubmodule l).toAffine.Point) : Prop :=
  n • P = 0 ∧ (P = 0 ∨ w (pointSubmodule P) = 0)

theorem smulNegNegZero {P : (weierstrassCurveSubmodule l).toAffine.Point} (hP : PointSubmoduleCondition n w P) : PointSubmoduleCondition n w (-P) :=
  ⟨by rw [smul_neg, hP.1, neg_zero],
    hP.2.imp (fun h => by rw [h, neg_zero]) (fun h => by rw [pointSubmoduleIdentity]; exact h)⟩

theorem nsmulAddAddZero (hS : UltrafilterTendstoTendstoCharZero l w n) {P Q : (weierstrassCurveSubmodule l).toAffine.Point} (hP : PointSubmoduleCondition n w P)
    (hQ : PointSubmoduleCondition n w Q) : PointSubmoduleCondition n w (P + Q) := by
  refine ⟨by rw [nsmul_add, hP.1, hQ.1, add_zero], ?_⟩
  by_cases hs : P + Q = 0
  · exact Or.inl hs
  right
  by_cases hP0 : P = 0
  · subst hP0; rw [zero_add]; exact hQ.2.resolve_left (by rintro rfl; exact hs (add_zero _))
  by_cases hAevalGtElim : Q = 0
  · subst hAevalGtElim; rw [add_zero]; exact hP.2.resolve_left hP0
  have hwP := hP.2.resolve_left hP0
  have hSubalgebraEqLog := hQ.2.resolve_left hAevalGtElim
  by_cases hPQ : P = Q
  · subst hPQ
    rw [← two_nsmul]
    exact pointSubmoduleEqZero_5 hS hP.1 hP0 (by rwa [two_nsmul]) hwP
  · exact (pointSubmoduleIdentity_27 hS hP.1 hQ.1 hP0 hAevalGtElim hwP hSubalgebraEqLog hPQ
      (fun h => hs (by rw [h, neg_add_cancel]))).1

def addSubgroupToAffine (hS : UltrafilterTendstoTendstoCharZero l w n) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) (hC : ∀ T ∈ C, n • T = 0) :
    AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point where
  carrier := {T | T ∈ C ∧ (T = 0 ∨ w (pointSubmodule T) = 0)}
  zero_mem' := ⟨C.zero_mem, Or.inl rfl⟩
  add_mem' := fun {a b} ha hb =>
    ⟨C.add_mem ha.1 hb.1, (nsmulAddAddZero hS ⟨hC a ha.1, ha.2⟩ ⟨hC b hb.1, hb.2⟩).2⟩
  neg_mem' := fun {a} ha => ⟨C.neg_mem ha.1, (smulNegNegZero ⟨hC a ha.1, ha.2⟩).2⟩

theorem pointSubmoduleIff (hS : UltrafilterTendstoTendstoCharZero l w n) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) (T : (weierstrassCurveSubmodule l).toAffine.Point) :
    T ∈ addSubgroupToAffine hS C hC ↔ T ∈ C ∧ (T = 0 ∨ w (pointSubmodule T) = 0) := Iff.rfl

theorem nsmulAddAddZero_2 (hS : UltrafilterTendstoTendstoCharZero l w n) {T : (weierstrassCurveSubmodule l).toAffine.Point} (hT : n • T = 0) (hT0Impl : T ≠ 0)
    (hPointSubmoduleBound : w l ≤ w (pointSubmodule T)) : PointSubmoduleCondition n w (T + toAffinePoint_6 l hS.hl) := by
  have hdescInProof : n • (T + toAffinePoint_6 l hS.hl) = 0 := by rw [nsmul_add, hT, hS.he0, add_zero]
  refine ⟨hdescInProof, ?_⟩
  by_cases he : T = toAffinePoint_6 l hS.hl
  · left; rw [he, ← two_nsmul, valueEqZero_670]
  right
  have hx0 : pointSubmodule T ≠ 0 := fun h => he (pIdentity_51 hS.hl T hT0Impl h)
  have hNeInProof : T + toAffinePoint_6 l hS.hl ≠ 0 := by
    intro h; apply he; rw [← unfoldPointEq hS.hl]; exact eq_neg_of_add_eq_zero_left h
  have h1 := hS.valueNonneg_3 hdescInProof hNeInProof
  rw [submoduleInProof_322 submoduleInProof l hS.hl hS.hl1Impl T hT0Impl he] at h1 ⊢
  rw [AddValuation.map_div] at h1 ⊢
  have hxTImpl : w (pointSubmodule T) ≠ ⊤ := by rwa [ne_eq, AddValuation.top_iff]
  have hLogBound_42 : w l ≠ ⊤ := by rw [ne_eq, AddValuation.top_iff]; exact hS.hl
  rcases castAddBaseVar (w l) with h | ⟨a, ha⟩
  · exact absurd h hLogBound_42
  rcases castAddBaseVar (w (pointSubmodule T)) with h | ⟨b, hb⟩
  · exact absurd h hxTImpl
  rw [ha, hb] at h1 hPointSubmoduleBound ⊢
  have hsub : ((a : WithTop ℤ) - (b : WithTop ℤ)) = ((a - b : ℤ) : WithTop ℤ) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, WithTop.coe_add, WithTop.LinearOrderedAddCommGroup.coe_neg]
  rw [hsub] at h1 ⊢
  have h1Impl : 0 ≤ a - b := by exact_mod_cast h1
  have h2' : a ≤ b := by exact_mod_cast hPointSubmoduleBound
  have : a - b = 0 := by omega
  rw [this]; rfl

theorem subMembership_44 (hS : UltrafilterTendstoTendstoCharZero l w n) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) {T T' : (weierstrassCurveSubmodule l).toAffine.Point} (hT : T ∈ C) (hT' : T' ∈ C)
    (hT0Impl : T ≠ 0) (hValueNeZero_25 : T' ≠ 0) (hw : w l ≤ w (pointSubmodule T)) (hw' : w l ≤ w (pointSubmodule T')) :
    T - T' ∈ addSubgroupToAffine hS C hC := by
  have hu := nsmulAddAddZero hS (nsmulAddAddZero_2 hS (hC T hT) hT0Impl hw) (smulNegNegZero (nsmulAddAddZero_2 hS (hC T' hT') hValueNeZero_25 hw'))
  have he : T + toAffinePoint_6 l hS.hl + -(T' + toAffinePoint_6 l hS.hl) = T - T' := by abel
  rw [he] at hu
  exact ⟨C.sub_mem hT hT', hu.2⟩

theorem subMemAdd_4 (hS : UltrafilterTendstoTendstoCharZero l w n) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) {S T : (weierstrassCurveSubmodule l).toAffine.Point} (hSC : S ∈ C) (hTsubC : T ∈ C) (t : ℤ)
    (ht0Impl : 0 < t) (htlImpl : (t : WithTop ℤ) < w l) (hwS : w (pointSubmodule S) = t) (hwTImpl : w (pointSubmodule T) = t) :
    S - T ∈ addSubgroupToAffine hS C hC ∨ S + T ∈ addSubgroupToAffine hS C hC := by
  by_cases h1 : S = T
  · left; rw [h1, sub_self]; exact (addSubgroupToAffine hS C hC).zero_mem
  by_cases h2 : S = -T
  · right; rw [h2, neg_add_cancel]; exact (addSubgroupToAffine hS C hC).zero_mem
  have hS0 : S ≠ 0 := hS.pNeZero_3 hwS
  have hT0Impl : T ≠ 0 := hS.pNeZero_3 hwTImpl
  have h := (submoduleFoldr_2 submoduleInProof l hS.hl hS.hl1Impl S T hS0 hT0Impl h1 h2).2
  have hb : w (4 * arrIdentity l * pointSubmodule S * pointSubmodule T) = ((2 * t : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hS.submoduleInProof_20, hS.arrIdentityEqZero, hwS, hwTImpl,
      zero_add, zero_add, ← WithTop.coe_add]
    congr 1; ring
  have e1 : (t : WithTop ℤ) ≤ w (pointSubmodule S + pointSubmodule T) := AddValuation.map_le_add w hwS.ge hwTImpl.ge
  have e2 : ((t + 1 : ℤ) : WithTop ℤ) ≤ w (pointSubmodule S * pointSubmodule T + l) := by
    apply AddValuation.map_le_add w
    · rw [AddValuation.map_mul, hwS, hwTImpl, ← WithTop.coe_add, WithTop.coe_le_coe]; omega
    · exact withTopLeX htlImpl
  have ha : ((2 * t + 1 : ℤ) : WithTop ℤ) ≤ w (2 * (pointSubmodule S + pointSubmodule T) * (pointSubmodule S * pointSubmodule T + l)) := by
    rw [AddValuation.map_mul, AddValuation.map_mul, hS.hw2Impl, zero_add]
    calc ((2 * t + 1 : ℤ) : WithTop ℤ) = ((t + (t + 1) : ℤ) : WithTop ℤ) := by congr 1; ring
      _ ≤ _ := withTopLeAdd e1 e2
  have hR : w (2 * (pointSubmodule S + pointSubmodule T) * (pointSubmodule S * pointSubmodule T + l) + 4 * arrIdentity l * pointSubmodule S * pointSubmodule T) =
      ((2 * t : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_add_eq_of_lt_right w (by
      rw [hb]; exact lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * t < 2 * t + 1)) ha), hb]
  rw [← h, AddValuation.map_mul, AddValuation.map_pow] at hR
  have hs : (t : WithTop ℤ) ≤ w (pointSubmodule S - pointSubmodule T) := AddValuation.map_le_sub w hwS.ge hwTImpl.ge
  have hA : S + T ≠ 0 := fun h0 => h2 (eq_neg_of_add_eq_zero_left h0)
  have hB : S - T ≠ 0 := sub_ne_zero.mpr h1
  by_contra hcon
  rw [not_or] at hcon
  have hp : ((1 : ℤ) : WithTop ℤ) ≤ w (pointSubmodule (S + T)) :=
    withTopLeX_3 (hS.valueNonneg_3 (by rw [nsmul_add, hC S hSC, hC T hTsubC, add_zero]) hA)
      (fun h0 => hcon.2 ⟨C.add_mem hSC hTsubC, Or.inr h0⟩)
  have hm : ((1 : ℤ) : WithTop ℤ) ≤ w (pointSubmodule (S - T)) :=
    withTopLeX_3 (hS.valueNonneg_3 (by rw [nsmul_sub, hC S hSC, hC T hTsubC, sub_zero]) hB)
      (fun h0 => hcon.1 ⟨C.sub_mem hSC hTsubC, Or.inr h0⟩)
  have hsum : ((1 : ℤ) : WithTop ℤ) ≤ w (pointSubmodule (S + T) + pointSubmodule (S - T)) := AddValuation.map_le_add w hp hm
  have h2s : ((t + t : ℤ) : WithTop ℤ) ≤ 2 • w (pointSubmodule S - pointSubmodule T) := by
    rw [two_nsmul]; exact withTopLeAdd hs hs
  have := withTopLeAdd hsum h2s
  rw [hR] at this
  have : 1 + (t + t) ≤ 2 * t := by exact_mod_cast this
  omega

theorem pointSubmoduleEqWithTop (hS : UltrafilterTendstoTendstoCharZero l w n) {T1 S : (weierstrassCurveSubmodule l).toAffine.Point} (hS0 : S ≠ 0)
    (hwS : w (pointSubmodule S) = 0) (t1 : ℤ) (ht0Impl : 0 < t1) (htlImpl : (t1 : WithTop ℤ) < w l)
    (hwTImpl : w (pointSubmodule T1) = t1) :
    w (pointSubmodule (T1 + S)) + w (pointSubmodule (T1 - S)) = ((2 * t1 : ℤ) : WithTop ℤ) := by
  have hT0Impl : T1 ≠ 0 := hS.pNeZero_3 hwTImpl
  have hNeInProof : t1 ≠ 0 := by omega
  have h1 : T1 ≠ S := by
    rintro rfl; rw [hwS] at hwTImpl; exact hNeInProof (by exact_mod_cast hwTImpl.symm)
  have h2 : T1 ≠ -S := by
    rintro rfl; rw [pointSubmoduleIdentity, hwS] at hwTImpl; exact hNeInProof (by exact_mod_cast hwTImpl.symm)
  have h := (submoduleFoldr_2 submoduleInProof l hS.hl hS.hl1Impl T1 S hT0Impl hS0 h1 h2).1
  have hd : w (pointSubmodule T1 - pointSubmodule S) = 0 := by
    rw [sub_eq_add_neg, AddValuation.map_add_eq_of_lt_right w (by
      rw [AddValuation.map_neg, hwS, hwTImpl]; exact_mod_cast ht0Impl), AddValuation.map_neg, hwS]
  have hp : w (pointSubmodule T1 * pointSubmodule S) = t1 := by rw [AddValuation.map_mul, hwTImpl, hwS, add_zero]
  have hr : w (pointSubmodule T1 * pointSubmodule S - l) = t1 := by rw [subIdentity_235 (by rw [hp]; exact htlImpl), hp]
  have h2' := congrArg w h
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hd, hr,
    smul_zero, add_zero] at h2'
  rw [h2', two_nsmul, ← WithTop.coe_add]; congr 1; ring

theorem pointSubmoduleEqT (hS : UltrafilterTendstoTendstoCharZero l w n) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C]
    (hC : ∀ T ∈ C, n • T = 0) {T : (weierstrassCurveSubmodule l).toAffine.Point} (hTsubC : T ∈ C) (t : ℤ) (ht0Impl : 0 < t)
    (htlImpl : (t : WithTop ℤ) < w l) (hwTImpl : w (pointSubmodule T) = t) {S' : (weierstrassCurveSubmodule l).toAffine.Point}
    (hS' : S' ∈ addSubgroupToAffine hS C hC) : w (pointSubmodule (T + S')) = t := by
  have hfin : (addSubgroupToAffine hS C hC : Set (weierstrassCurveSubmodule l).toAffine.Point).Finite :=
    (Set.toFinite (C : Set (weierstrassCurveSubmodule l).toAffine.Point)).subset (fun x hx => hx.1)
  obtain ⟨S1, hS1, hminImpl⟩ := Set.exists_min_image _ (fun S => w (pointSubmodule (T + S))) hfin
    ⟨0, (addSubgroupToAffine hS C hC).zero_mem⟩
  have hAddEqAddMem_2 : T + S1 ∈ C := C.add_mem hTsubC hS1.1
  have hle : w (pointSubmodule (T + S1)) ≤ t := by
    have := hminImpl 0 (addSubgroupToAffine hS C hC).zero_mem; rwa [add_zero, hwTImpl] at this
  have hCoefficientNormIdentity : T + S1 ∉ addSubgroupToAffine hS C hC := by
    intro h
    have h' : T ∈ addSubgroupToAffine hS C hC := by
      have := (addSubgroupToAffine hS C hC).sub_mem h hS1; rwa [add_sub_cancel_right] at this
    rcases h'.2 with h0 | h0
    · exact hS.pNeZero_3 hwTImpl h0
    · rw [hwTImpl] at h0; exact (by omega : t ≠ 0) (by exact_mod_cast h0)
  have hExpBound_10 : T + S1 ≠ 0 := fun h => hCoefficientNormIdentity (h ▸ (addSubgroupToAffine hS C hC).zero_mem)
  have hnn : 0 ≤ w (pointSubmodule (T + S1)) := hS.valueNonneg_3 (hC _ hAddEqAddMem_2) hExpBound_10
  have hNeInProof : w (pointSubmodule (T + S1)) ≠ 0 := fun h => hCoefficientNormIdentity ⟨hAddEqAddMem_2, Or.inr h⟩
  rcases castAddBaseVar (w (pointSubmodule (T + S1))) with h | ⟨t1, ht1Impl⟩
  · rw [h] at hle; exact absurd hle (by simp)
  rw [ht1Impl] at hle hnn hNeInProof
  have hAddValuation_14 : t1 ≤ t := by exact_mod_cast hle
  have ht1pos : 0 < t1 := by
    have a : 0 ≤ t1 := by exact_mod_cast hnn
    have b : t1 ≠ 0 := fun h => hNeInProof (by rw [h]; rfl)
    omega
  have hWithTopEqLtOfLeOfLt : (t1 : WithTop ℤ) < w l := lt_of_le_of_lt hle htlImpl
  have key : ∀ S ∈ addSubgroupToAffine hS C hC, w (pointSubmodule (T + S1 + S)) = t1 := by
    intro S hValuationIdentity_2
    by_cases hS0 : S = 0
    · rw [hS0, add_zero, ht1Impl]
    have hp := pointSubmoduleEqWithTop hS hS0 (hValuationIdentity_2.2.resolve_left hS0) t1 ht1pos hWithTopEqLtOfLeOfLt ht1Impl
    have a1 : w (pointSubmodule (T + S1)) ≤ w (pointSubmodule (T + S1 + S)) := by
      have := hminImpl (S1 + S) ((addSubgroupToAffine hS C hC).add_mem hS1 hValuationIdentity_2); rwa [← add_assoc] at this
    have a2 : w (pointSubmodule (T + S1)) ≤ w (pointSubmodule (T + S1 - S)) := by
      have := hminImpl (S1 - S) ((addSubgroupToAffine hS C hC).sub_mem hS1 hValuationIdentity_2); rwa [← add_sub_assoc] at this
    rw [ht1Impl] at a1 a2
    exact xEqT_2 a1 a2 hp
  have tendstoFilter_6 : w (pointSubmodule T) = t1 := by
    have := key (-S1) ((addSubgroupToAffine hS C hC).neg_mem hS1); rwa [add_neg_cancel_right] at this
  have := key (S' - S1) ((addSubgroupToAffine hS C hC).sub_mem hS' hS1)
  rw [show T + S1 + (S' - S1) = T + S' by abel] at this
  rw [this]; rw [hwTImpl] at tendstoFilter_6; exact tendstoFilter_6.symm

end Main

section Count
variable {l : submoduleInProof} {w : AddValuation submoduleInProof (WithTop ℤ)}

def val (w : AddValuation submoduleInProof (WithTop ℤ)) (T : (weierstrassCurveSubmodule l).toAffine.Point) : ℤ := WithTop.untopD 0 (w (pointSubmodule T))

theorem withTopEqX {X : WithTop ℤ} (h : X ≠ ⊤) : ((WithTop.untopD 0 X : ℤ) : WithTop ℤ) = X := by
  rcases castAddBaseVar X with rfl | ⟨m, rfl⟩
  · exact absurd rfl h
  · rw [WithTop.untopD_coe]

theorem withTopIff_2 (X : WithTop ℤ) (t : ℤ) :
    (X ≤ (t : WithTop ℤ) ∧ X ≤ ((t - 1 : ℤ) : WithTop ℤ)) ↔ X ≤ ((t - 1 : ℤ) : WithTop ℤ) := by
  rcases castAddBaseVar X with rfl | ⟨m, rfl⟩
  · simp
  · rw [WithTop.coe_le_coe, WithTop.coe_le_coe]; omega

theorem withTopIff (X : WithTop ℤ) (t : ℤ) :
    (X ≤ (t : WithTop ℤ) ∧ ¬ X ≤ ((t - 1 : ℤ) : WithTop ℤ)) ↔ X = (t : WithTop ℤ) := by
  rcases castAddBaseVar X with rfl | ⟨m, rfl⟩
  · simp
  · rw [WithTop.coe_le_coe, WithTop.coe_le_coe, WithTop.coe_eq_coe]; omega

theorem filterIdentity_40 (CsImpl : Finset (weierstrassCurveSubmodule l).toAffine.Point) (t : ℤ) :
    ∑ T ∈ CsImpl.filter (fun T => w (pointSubmodule T) ≤ (t : WithTop ℤ)), val w T =
      ∑ T ∈ CsImpl.filter (fun T => w (pointSubmodule T) ≤ ((t - 1 : ℤ) : WithTop ℤ)), val w T +
        ((CsImpl.filter (fun T => w (pointSubmodule T) = (t : WithTop ℤ))).card : ℤ) * t := by
  rw [← Finset.sum_filter_add_sum_filter_not (CsImpl.filter (fun T => w (pointSubmodule T) ≤ (t : WithTop ℤ)))
    (fun T => w (pointSubmodule T) ≤ ((t - 1 : ℤ) : WithTop ℤ)), Finset.filter_filter, Finset.filter_filter]
  rw [Finset.filter_congr (fun T _ => withTopIff_2 (w (pointSubmodule T)) t),
    Finset.filter_congr (fun T _ => withTopIff (w (pointSubmodule T)) t)]
  congr 1
  rw [Finset.sum_congr rfl (g := fun _ => t), Finset.sum_const, nsmul_eq_mul]
  intro T hT
  rw [val, (Finset.mem_filter.1 hT).2, WithTop.untopD_coe]

theorem esymmMemK0 (K0 : Subfield submoduleInProof) (s : Multiset submoduleInProof)
    (h : ∀ i, ((s.map fun x => X - Polynomial.C x).prod).coeff i ∈ K0) (m : ℕ)
    (hm : m ≤ Multiset.card s) : s.esymm m ∈ K0 := by
  have h1 := Multiset.prod_X_sub_C_coeff s (k := Multiset.card s - m) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hm] at h1
  have h2 : s.esymm m = (-1) ^ m *
      ((s.map fun x => X - Polynomial.C x).prod).coeff (Multiset.card s - m) := by
    rw [h1, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [h2]
  exact K0.mul_mem (K0.pow_mem (K0.neg_mem K0.one_mem) _) (h _)

theorem pointSubmoduleIdentity_5 (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) (CsImpl : Finset (weierstrassCurveSubmodule l).toAffine.Point)
    (hCs : (CsImpl : Set (weierstrassCurveSubmodule l).toAffine.Point) = toAffinePoint_12 l C) :
    MvPolynomialIsHomogeneousCondition_2 l C = ((CsImpl.val.map pointSubmodule).map fun x => X - Polynomial.C x).prod := by
  rw [MvPolynomialIsHomogeneousCondition_2, ← hCs, finprod_mem_coe_finset, Finset.prod_eq_multiset_prod, Multiset.map_map]
  rfl

theorem iccLeLog (K0 : Subfield submoduleInProof) (e : ℕ)
    (hK : ∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ))
    (CsImpl : Finset (weierstrassCurveSubmodule l).toAffine.Point)
    (hcoefImpl : ∀ i, (((CsImpl.val.map pointSubmodule).map fun x => X - Polynomial.C x).prod).coeff i ∈ K0) (u : ℤ) :
    (e : ℤ) ∣ ∑ T ∈ CsImpl.filter (fun T => w (pointSubmodule T) ≤ (u : WithTop ℤ)), val w T := by
  have key : ∀ m, m ≤ Multiset.card (CsImpl.val.map pointSubmodule) → ∀ z : ℤ,
      w ((CsImpl.val.map pointSubmodule).esymm m) = (z : WithTop ℤ) → (e : ℤ) ∣ z := by
    intro m hm z hz
    have hinImpl := esymmMemK0 K0 _ hcoefImpl m hm
    have hNeInProof : (CsImpl.val.map pointSubmodule).esymm m ≠ 0 := by
      intro h0; rw [h0, AddValuation.map_zero] at hz; exact WithTop.top_ne_coe hz
    obtain ⟨k, hk⟩ := hK _ hinImpl hNeInProof
    rw [hk] at hz
    exact ⟨k, (WithTop.coe_eq_coe.1 hz).symm⟩
  have hG := IsogenyEstimates.G.withTopRecTopCoe submoduleInProof w (CsImpl.val.map pointSubmodule) (u : WithTop ℤ)
  refine key _ (Multiset.card_le_card (Multiset.filter_le _ _)) _ (hG.trans ?_)
  rw [Multiset.filter_map, Multiset.map_map,
    Multiset.filter_congr (p := (fun x => w x ≤ (u : WithTop ℤ)) ∘ pointSubmodule)
      (q := fun T => w (pointSubmodule T) ≤ (u : WithTop ℤ)) (fun _ _ => Iff.rfl)]
  rw [WithTop.coe_sum, Finset.sum_eq_multiset_sum, Finset.filter_val]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro T hT
  have h2 := (Multiset.mem_filter.1 hT).2
  simp only [Function.comp, val]
  exact (withTopEqX (ne_top_of_le_ne_top WithTop.coe_ne_top h2)).symm

end Count

section CoeffCondition
variable {l : submoduleInProof} {w : AddValuation submoduleInProof (WithTop ℤ)} {n : ℕ}

theorem filterEqCard_2 (hS : UltrafilterTendstoTendstoCharZero l w n) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C]
    (hC : ∀ T ∈ C, n • T = 0) (CsImpl : Finset (weierstrassCurveSubmodule l).toAffine.Point)
    (hCs : ∀ T, T ∈ CsImpl ↔ T ∈ C ∧ T ≠ 0) (finiteSet_17 : Finset (weierstrassCurveSubmodule l).toAffine.Point)
    (hIff_4 : ∀ T, T ∈ finiteSet_17 ↔ T ∈ addSubgroupToAffine hS C hC) {powerSeries : (weierstrassCurveSubmodule l).toAffine.Point} (hT0Impl : powerSeries ∈ C) (t : ℤ)
    (ht0Impl : 0 < t) (htlImpl : (t : WithTop ℤ) < w l) (pointSubmodulePowerSeries : w (pointSubmodule powerSeries) = t) :
    (CsImpl.filter (fun T => w (pointSubmodule T) = (t : WithTop ℤ))).card = finiteSet_17.card ∨
      (CsImpl.filter (fun T => w (pointSubmodule T) = (t : WithTop ℤ))).card = 2 * finiteSet_17.card := by
  classical
  have hCNotMemAdjoin : (finiteSet_17.image (fun S => powerSeries + S)).card = finiteSet_17.card :=
    Finset.card_image_of_injective _ (add_right_injective powerSeries)
  have hCBound_2 : (finiteSet_17.image (fun S => -powerSeries + S)).card = finiteSet_17.card :=
    Finset.card_image_of_injective _ (add_right_injective (-powerSeries))
  have hwn : w (pointSubmodule (-powerSeries)) = t := by rw [pointSubmoduleIdentity]; exact pointSubmodulePowerSeries
  have hL : CsImpl.filter (fun T => w (pointSubmodule T) = (t : WithTop ℤ)) =
      finiteSet_17.image (fun S => powerSeries + S) ∪ finiteSet_17.image (fun S => -powerSeries + S) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, hCs, hIff_4]
    constructor
    · rintro ⟨⟨hTsubC, _⟩, hwTImpl⟩
      rcases subMemAdd_4 hS C hC hTsubC hT0Impl t ht0Impl htlImpl hwTImpl pointSubmodulePowerSeries with h | h
      · left; exact ⟨T - powerSeries, h, by abel⟩
      · right; exact ⟨T + powerSeries, h, by abel⟩
    · rintro (⟨S, hS', rfl⟩ | ⟨S, hS', rfl⟩)
      · have hw := pointSubmoduleEqT hS C hC hT0Impl t ht0Impl htlImpl pointSubmodulePowerSeries hS'
        exact ⟨⟨C.add_mem hT0Impl hS'.1, hS.pNeZero_3 hw⟩, hw⟩
      · have hw := pointSubmoduleEqT hS C hC (C.neg_mem hT0Impl) t ht0Impl htlImpl hwn hS'
        exact ⟨⟨C.add_mem (C.neg_mem hT0Impl) hS'.1, hS.pNeZero_3 hw⟩, hw⟩
  rw [hL]
  by_cases hm : -powerSeries - powerSeries ∈ addSubgroupToAffine hS C hC
  · left
    have hsub : finiteSet_17.image (fun S => -powerSeries + S) ⊆ finiteSet_17.image (fun S => powerSeries + S) := by
      intro T hT
      simp only [Finset.mem_image, hIff_4] at hT ⊢
      obtain ⟨S, hS', rfl⟩ := hT
      exact ⟨-powerSeries - powerSeries + S, (addSubgroupToAffine hS C hC).add_mem hm hS', by abel⟩
    rw [Finset.union_eq_left.2 hsub, hCNotMemAdjoin]
  · right
    have hd : Disjoint (finiteSet_17.image (fun S => powerSeries + S)) (finiteSet_17.image (fun S => -powerSeries + S)) := by
      rw [Finset.disjoint_left]
      intro T sumCondition_5 hTB
      simp only [Finset.mem_image, hIff_4] at sumCondition_5 hTB
      obtain ⟨S, hS', rfl⟩ := sumCondition_5
      obtain ⟨S', hS'', h⟩ := hTB
      apply hm
      have he : -powerSeries - powerSeries = S - S' := by
        rw [show -powerSeries - powerSeries = (-powerSeries + S') - S' - powerSeries by abel, h]; abel
      rw [he]; exact (addSubgroupToAffine hS C hC).sub_mem hS' hS''
    rw [Finset.card_union_of_disjoint hd, hCNotMemAdjoin, hCBound_2]; ring

theorem cardLeMul_16 (L : Finset ℤ) (a W e : ℤ) (ha : 0 < a) (he : 0 < e) (hW : 0 < W)
    (heW : e ∣ W) (hL : ∀ t ∈ L, 0 < t ∧ t < W ∧ e ∣ 2 * a * t) :
    (L.card : ℤ) * e + e ≤ 2 * a * W := by
  obtain ⟨K, hK⟩ : e ∣ 2 * a * W := Dvd.dvd.mul_left heW _
  have hCoefficientNormEqMulPos : 0 < K := by
    by_contra h; rw [not_lt] at h
    have : e * K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le h
    have : 0 < 2 * a * W := by positivity
    linarith
  have hinj : Set.InjOn (fun t => 2 * a * t / e) (L : Set ℤ) := by
    intro t ht t' ht' h
    obtain ⟨k, hk⟩ := (hL t ht).2.2
    obtain ⟨k', hk'⟩ := (hL t' ht').2.2
    simp only at h
    rw [hk, hk', Int.mul_ediv_cancel_left _ he.ne', Int.mul_ediv_cancel_left _ he.ne'] at h
    have h2 : 2 * a * t = 2 * a * t' := by rw [hk, hk', h]
    have h2aImpl : 2 * a ≠ 0 := by positivity
    exact mul_left_cancel₀ h2aImpl h2
  have hmaps : ∀ t ∈ L, 2 * a * t / e ∈ Finset.Ioo 0 K := by
    intro t ht
    obtain ⟨h0, hWt, k, hk⟩ := hL t ht
    rw [hk, Int.mul_ediv_cancel_left _ he.ne', Finset.mem_Ioo]
    have h1 : 0 < 2 * a * t := by positivity
    have h2 : 2 * a * t < 2 * a * W := by
      have : 0 < 2 * a := by positivity
      exact mul_lt_mul_of_pos_left hWt this
    constructor
    · by_contra hk0Impl; rw [not_lt] at hk0Impl
      have : e * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le hk0Impl
      linarith
    · by_contra hk0Impl; rw [not_lt] at hk0Impl
      have : e * K ≤ e * k := mul_le_mul_of_nonneg_left hk0Impl he.le
      linarith
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Ioo, sub_zero] at hc
  have hc' : (L.card : ℤ) ≤ K - 1 := by
    have := Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ K - 1)
    omega
  have : (L.card : ℤ) * e ≤ (K - 1) * e := mul_le_mul_of_nonneg_right hc' he.le
  nlinarith

end CoeffCondition

theorem logBound_55 (N Z M H a L e W : ℤ) (hc : N ≤ Z + M + H + 1) (hZImpl : Z + 1 ≤ a) (hH : H ≤ a)
    (hM : M ≤ 2 * a * L) (hlev : L * e + e ≤ 2 * a * W) (he : 0 ≤ e) (ha : 0 ≤ a) :
    N * e ≤ 4 * W * a ^ 2 := by
  have h1 : N ≤ 2 * a + 2 * a * L := by linarith
  have a1 := mul_le_mul_of_nonneg_right h1 he
  have a2 := mul_le_mul_of_nonneg_left hlev (by linarith : (0 : ℤ) ≤ 2 * a)
  nlinarith

section Final

theorem submoduleMatrix_111 (hC3 : SubmoduleCharZeroCondition_3) : matrixLeSubmodule := by
  intro submoduleInProof _ _ _ w l hl hl1Impl C _ K0 e wl coreInProof_93 hwl hWlPos hValueNonneg_38 hcoefImpl hK
  classical
  have cardInProof_125 : ∀ T ∈ C, valuationIdentity l C • T = 0 := by
    intro T hT
    have h := card_nsmul_eq_zero' (G := C) (x := ⟨T, hT⟩)
    have h2 : ((Nat.card C • (⟨T, hT⟩ : C) : C) : (weierstrassCurveSubmodule l).toAffine.Point) =
        ((0 : C) : (weierstrassCurveSubmodule l).toAffine.Point) := by rw [h]
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h2
    exact h2
  have hC : ∀ T ∈ C, (2 * valuationIdentity l C) • T = 0 := by
    intro T hT; rw [mul_smul, cardInProof_125 T hT, smul_zero]
  have hNpos : 0 < valuationIdentity l C := Nat.card_pos
  have hSubmoduleEqBy_43 : 0 ≤ w (2 : submoduleInProof) := by
    have := submoduleNonneg_9 w 2; simpa using this
  have hsplit := coreInProof_93
  rw [AddValuation.map_mul] at hsplit
  have hw2Impl : w (2 : submoduleInProof) = 0 :=
    (aIdentity_133 hSubmoduleEqBy_43 (submoduleNonneg_9 w _) le_rfl (by rw [add_zero]; exact hsplit)).1
  have hAddValuation_15 : 0 < w l := by rw [hwl]; exact_mod_cast hWlPos
  have hS : UltrafilterTendstoTendstoCharZero l w (2 * valuationIdentity l C) :=
    { hl := hl, hl1Impl := hl1Impl, hC3 := hC3, hwl := hAddValuation_15, hn := by omega,
      hwn := by push_cast; exact coreInProof_93, hw2Impl := hw2Impl,
      he0 := by rw [mul_comm, mul_smul, valueEqZero_670, smul_zero] }
  obtain ⟨k, hk⟩ := hK l hValueNonneg_38 hl
  rw [hwl] at hk
  have hWithTopIdentity_6 : (wl : ℤ) = e * k := WithTop.coe_eq_coe.1 hk
  have hEPos : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h] at hWithTopIdentity_6; simp at hWithTopIdentity_6; omega
    · exact h
  have hAddValuation_9 : (e : ℤ) ∣ (wl : ℤ) := ⟨k, hWithTopIdentity_6⟩
  have hfin : (C : Set (weierstrassCurveSubmodule l).toAffine.Point).Finite := Set.toFinite _
  have hToAffineEqSubset : (addSubgroupToAffine hS C hC : Set (weierstrassCurveSubmodule l).toAffine.Point).Finite := hfin.subset (fun x hx => hx.1)
  set CsImpl := hfin.toFinset.erase 0 with toFinsetErase
  have hCs : ∀ T, T ∈ CsImpl ↔ T ∈ C ∧ T ≠ 0 := by
    intro T; rw [toFinsetErase, Finset.mem_erase, Set.Finite.mem_toFinset]; exact and_comm
  have hToAffineIdentity_3 : (CsImpl : Set (weierstrassCurveSubmodule l).toAffine.Point) = toAffinePoint_12 l C := by
    ext T; rw [Finset.mem_coe, hCs]; rfl
  set finiteSet_17 := hToAffineEqSubset.toFinset with toFinsetInProof_4
  have hIff_4 : ∀ T, T ∈ finiteSet_17 ↔ T ∈ addSubgroupToAffine hS C hC := fun T => Set.Finite.mem_toFinset _
  have hN : valuationIdentity l C = CsImpl.card + 1 := by
    rw [toFinsetErase, Finset.card_erase_add_one ((Set.Finite.mem_toFinset _).2 C.zero_mem), valuationIdentity,
      ← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq]
    rfl
  have hα : Nat.card (addSubgroupToAffine hS C hC) = finiteSet_17.card := by
    rw [toFinsetInProof_4, ← Set.ncard_eq_toFinset_card _ hToAffineEqSubset, ← Nat.card_coe_set_eq]
    rfl
  have hCardEqCardPos : 0 < finiteSet_17.card := Finset.card_pos.2 ⟨0, (hIff_4 0).2 (addSubgroupToAffine hS C hC).zero_mem⟩
  have hPointSubmoduleEqBy : ∀ i, (((CsImpl.val.map pointSubmodule).map fun x => X - Polynomial.C x).prod).coeff i ∈ K0 := by
    intro i; rw [← pointSubmoduleIdentity_5 C CsImpl hToAffineIdentity_3]; exact hcoefImpl i

  have hnn : ∀ T ∈ CsImpl, 0 ≤ w (pointSubmodule T) := fun T hT =>
    hS.valueNonneg_3 (hC T ((hCs T).1 hT).1) ((hCs T).1 hT).2
  set Z := CsImpl.filter (fun T => w (pointSubmodule T) = 0) with spaceInProof_38
  set SubmoduleSubmoduleConditionCondition := CsImpl.filter (fun T => 0 < w (pointSubmodule T) ∧ w (pointSubmodule T) < w l) with filterPointSubmodule_2
  set HsImpl := CsImpl.filter (fun T => w l ≤ w (pointSubmodule T)) with filterPointSubmodule
  have hcover : CsImpl.card ≤ Z.card + SubmoduleSubmoduleConditionCondition.card + HsImpl.card := by
    have hsub : CsImpl ⊆ Z ∪ SubmoduleSubmoduleConditionCondition ∪ HsImpl := by
      intro T hT
      simp only [spaceInProof_38, filterPointSubmodule_2, filterPointSubmodule, Finset.mem_union, Finset.mem_filter]
      rcases (hnn T hT).lt_or_eq with h | h
      · rcases lt_or_ge (w (pointSubmodule T)) (w l) with h' | h'
        · exact Or.inl (Or.inr ⟨hT, h, h'⟩)
        · exact Or.inr ⟨hT, h'⟩
      · exact Or.inl (Or.inl ⟨hT, h.symm⟩)
    calc CsImpl.card ≤ (Z ∪ SubmoduleSubmoduleConditionCondition ∪ HsImpl).card := Finset.card_le_card hsub
      _ ≤ (Z ∪ SubmoduleSubmoduleConditionCondition).card + HsImpl.card := Finset.card_union_le _ _
      _ ≤ Z.card + SubmoduleSubmoduleConditionCondition.card + HsImpl.card := by have := Finset.card_union_le Z SubmoduleSubmoduleConditionCondition; omega
  have hZImpl : Z.card + 1 ≤ finiteSet_17.card := by
    have hsub : Z ⊆ finiteSet_17.erase 0 := by
      intro T hT
      rw [spaceInProof_38, Finset.mem_filter, hCs] at hT
      rw [Finset.mem_erase, hIff_4]
      exact ⟨hT.1.2, hT.1.1, Or.inr hT.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((hIff_4 0).2 (addSubgroupToAffine hS C hC).zero_mem)] at this
    omega
  have hH : HsImpl.card ≤ finiteSet_17.card := by
    rcases HsImpl.eq_empty_or_nonempty with h | ⟨T1, coefficientNormInProof⟩
    · rw [h, Finset.card_empty]; exact Nat.zero_le _
    rw [filterPointSubmodule, Finset.mem_filter, hCs] at coefficientNormInProof
    have hsub : HsImpl ⊆ finiteSet_17.image (fun S => T1 + S) := by
      intro T hT
      rw [filterPointSubmodule, Finset.mem_filter, hCs] at hT
      rw [Finset.mem_image]
      exact ⟨T - T1, (hIff_4 _).2 (subMembership_44 hS C hC hT.1.1 coefficientNormInProof.1.1 hT.1.2 coefficientNormInProof.1.2 hT.2 coefficientNormInProof.2),
        by abel⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hlevel : ∀ powerSeries ∈ SubmoduleSubmoduleConditionCondition, 0 < val w powerSeries ∧ ((val w powerSeries : ℤ) : WithTop ℤ) < w l ∧
      w (pointSubmodule powerSeries) = ((val w powerSeries : ℤ) : WithTop ℤ) ∧ powerSeries ∈ C := by
    intro powerSeries hT0Impl
    rw [filterPointSubmodule_2, Finset.mem_filter, hCs] at hT0Impl
    obtain ⟨⟨hTsubC, _⟩, h0, hl'⟩ := hT0Impl
    have hNeInProof : w (pointSubmodule powerSeries) ≠ ⊤ := ne_top_of_lt hl'
    have heq : w (pointSubmodule powerSeries) = ((val w powerSeries : ℤ) : WithTop ℤ) := (withTopEqX hNeInProof).symm
    refine ⟨?_, by rw [← heq]; exact hl', heq, hTsubC⟩
    rw [heq] at h0; exact_mod_cast h0
  have hZModEqBy_3 : ∀ powerSeries ∈ SubmoduleSubmoduleConditionCondition,
      (CsImpl.filter (fun T => w (pointSubmodule T) = ((val w powerSeries : ℤ) : WithTop ℤ))).card = finiteSet_17.card ∨
        (CsImpl.filter (fun T => w (pointSubmodule T) = ((val w powerSeries : ℤ) : WithTop ℤ))).card = 2 * finiteSet_17.card := by
    intro powerSeries hT0Impl
    obtain ⟨h0, hl', heq, hTsubC⟩ := hlevel powerSeries hT0Impl
    exact filterEqCard_2 hS C hC CsImpl hCs finiteSet_17 hIff_4 hTsubC _ h0 hl' heq
  have separableInProof_20 : SubmoduleSubmoduleConditionCondition.card ≤ (2 * finiteSet_17.card) * (SubmoduleSubmoduleConditionCondition.image (val w)).card := by
    apply Finset.card_le_mul_card_image
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨powerSeries, hT0Impl, rfl⟩ := ht
    have hsub : SubmoduleSubmoduleConditionCondition.filter (fun T => val w T = val w powerSeries) ⊆
        CsImpl.filter (fun T => w (pointSubmodule T) = ((val w powerSeries : ℤ) : WithTop ℤ)) := by
      intro T hT
      rw [Finset.mem_filter] at hT
      obtain ⟨-, -, heq, -⟩ := hlevel T hT.1
      have symplecticGroupInProof_18 := hT.1
      rw [filterPointSubmodule_2, Finset.mem_filter] at symplecticGroupInProof_18
      rw [Finset.mem_filter]
      exact ⟨symplecticGroupInProof_18.1, by rw [heq, hT.2]⟩
    have := Finset.card_le_card hsub
    rcases hZModEqBy_3 powerSeries hT0Impl with h | h <;> omega
  have hdvd : ∀ t ∈ SubmoduleSubmoduleConditionCondition.image (val w),
      0 < t ∧ t < (wl : ℤ) ∧ (e : ℤ) ∣ 2 * (finiteSet_17.card : ℤ) * t := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨powerSeries, hT0Impl, rfl⟩ := ht
    obtain ⟨h0, hl', heq, hTsubC⟩ := hlevel powerSeries hT0Impl
    refine ⟨h0, ?_, ?_⟩
    · rw [hwl] at hl'; exact_mod_cast hl'
    · have hd := filterIdentity_40 (w := w) CsImpl (val w powerSeries)
      have d1 := iccLeLog K0 e hK CsImpl hPointSubmoduleEqBy (val w powerSeries)
      have d2 := iccLeLog K0 e hK CsImpl hPointSubmoduleEqBy (val w powerSeries - 1)
      have d3 : (e : ℤ) ∣
          ((CsImpl.filter (fun T => w (pointSubmodule T) = ((val w powerSeries : ℤ) : WithTop ℤ))).card : ℤ) * val w powerSeries := by
        have := dvd_sub d1 d2
        rwa [hd, add_sub_cancel_left] at this
      rcases hZModEqBy_3 powerSeries hT0Impl with h | h
      · rw [h] at d3
        have : 2 * (finiteSet_17.card : ℤ) * val w powerSeries = 2 * ((finiteSet_17.card : ℤ) * val w powerSeries) := by ring
        rw [this]; exact Dvd.dvd.mul_left d3 2
      · rw [h] at d3; push_cast at d3; exact d3
  have hlev := cardLeMul_16 (SubmoduleSubmoduleConditionCondition.image (val w)) (finiteSet_17.card : ℤ) (wl : ℤ) (e : ℤ)
    (by exact_mod_cast hCardEqCardPos) (by exact_mod_cast hEPos) (by exact_mod_cast hWlPos) hAddValuation_9 hdvd
  refine ⟨addSubgroupToAffine hS C hC, fun T => Iff.rfl, ?_, ?_⟩
  · intro h
    rcases h.2 with h0 | h0
    · exact absurd h0 (by simp [toAffinePoint_6])
    · rw [pointSubmoduleEqZero_3, AddValuation.map_zero] at h0; exact absurd h0 (by simp)
  · rw [hα]
    have hM' : (SubmoduleSubmoduleConditionCondition.card : ℤ) ≤ 2 * (finiteSet_17.card : ℤ) * (SubmoduleSubmoduleConditionCondition.image (val w)).card := by
      exact_mod_cast separableInProof_20
    have hc' : ((valuationIdentity l C : ℕ) : ℤ) ≤ Z.card + SubmoduleSubmoduleConditionCondition.card + HsImpl.card + 1 := by
      rw [hN]; exact_mod_cast Nat.add_le_add_right hcover 1
    have hZ' : (Z.card : ℤ) + 1 ≤ finiteSet_17.card := by exact_mod_cast hZImpl
    have hHImpl : (HsImpl.card : ℤ) ≤ finiteSet_17.card := by exact_mod_cast hH
    have hfin' := logBound_55 _ _ _ _ _ _ _ _ hc' hZ' hHImpl hM' hlev (Nat.cast_nonneg e)
      (Nat.cast_nonneg finiteSet_17.card)
    exact_mod_cast hfin'

end Final

end IsogenyEstimates.C.MaxSynthPendingDepthToValuationTheory

namespace IsogenyEstimates.C

theorem mvPolynomialInProof_291 : IsogenyEstimates.C.matrixLeSubmodule := MaxSynthPendingDepthToValuationTheory.submoduleMatrix_111 submodulePointSubmodule

end IsogenyEstimates.C
