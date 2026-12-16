import P.CanonicalClassInequality.LatticeChernInequality.DisjointUnion
import P.CanonicalClassInequality.LatticeChernInequality.Frames

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace unfoldClosed_2

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
  [Algebra Ω F] [Algebra F K]

variable (L Ω F) in
def P (D : IsPrimeTrdegCondition K) : Prop :=
  ∃ (l : List F) (R : Finset F), AlgebraMapCondition_6 Ω l ∧ rootsInProof R ∧ ReadCondition L Ω (sumInProof_7 K l) (D + isAlgClosedIsLocalRing K R)

theorem memUnionLeft {S T : Finset F} (h : rootsInProof S) : rootsInProof (S ∪ T) :=
  let ⟨s, hs, h0⟩ := h
  ⟨s, Finset.mem_union_left _ hs, h0⟩

theorem maxIdentity_183 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ} (h1 : a ≤ b)
    (h2 : b ≤ c) :
    max (max a b) c * max (max (a * b) (b * c)) (c * a) = max a b * max b c * max c a := by
  have e1 : max a b = b := max_eq_right h1
  have e2 : max b c = c := max_eq_right h2
  have e3Impl : max c a = c := max_eq_left (h1.trans h2)
  have e4 : max (a * b) (b * c) = b * c :=
    max_eq_right (by rw [mul_comm b c]; exact mul_le_mul_left (h1.trans h2) b)
  have e5 : max (b * c) (c * a) = b * c :=
    max_eq_left (by rw [mul_comm b c]; exact mul_le_mul_right h1 c)
  rw [e1, e2, e3Impl, e4, e5]
  exact mul_comm _ _

theorem triImpl {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (x y z : Γ) :
    max (max x y) z * max (max (x * y) (y * z)) (z * x) = max x y * max y z * max z x := by
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
    rcases le_total x z with h3 | h3
  all_goals first
    | exact maxIdentity_183 (a := x) (b := y) (c := z) (by assumption) (by assumption)
    | (have h := maxIdentity_183 (a := x) (b := z) (c := y) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)
    | (have h := maxIdentity_183 (a := y) (b := x) (c := z) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)
    | (have h := maxIdentity_183 (a := y) (b := z) (c := x) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)
    | (have h := maxIdentity_183 (a := z) (b := x) (c := y) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)
    | (have h := maxIdentity_183 (a := z) (b := y) (c := x) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)

theorem filterEqOne (V : ValuationSubring K) (X Y : K) (e : Y = X - 1) :
    max (V.valuation X) (V.valuation Y) = max 1 (V.valuation X) := by
  subst e
  apply le_antisymm
  · refine max_le (le_max_right _ _) ?_
    have := V.valuation.map_sub X 1
    rw [map_one] at this
    exact this.trans (max_comm _ _).le
  · refine max_le ?_ (le_max_left _ _)
    have := V.valuation.map_sub X (X - 1)
    rwa [sub_sub_cancel, map_one] at this

theorem maxIdentity_122 (V : ValuationSubring K) (X Y : K) (e : Y = X - 1) :
    max 1 (V.valuation Y) = max 1 (V.valuation X) := by
  subst e
  apply le_antisymm
  · refine max_le (le_max_left _ _) ?_
    have := V.valuation.map_sub X 1
    rw [map_one] at this
    exact this.trans (max_comm _ _).le
  · refine max_le (le_max_left _ _) ?_
    have := V.valuation.map_add (X - 1) 1
    rw [sub_add_cancel, map_one] at this
    exact this.trans (max_comm _ _).le

section Closed

variable [IsAlgClosed K]

theorem P.congr {D D' : IsPrimeTrdegCondition K} (h : P L Ω F D) (e : ReadCondition L Ω D D') : P L Ω F D' := by
  obtain ⟨l, R, hl, hR, hs⟩ := h
  exact ⟨l, R, hl, hR, fun V hV => by rw [hs V hV, addBound_14, addBound_14, e V hV]⟩

theorem P.add {D D' : IsPrimeTrdegCondition K} (h : P L Ω F D) (h' : P L Ω F D') : P L Ω F (D + D') := by
  obtain ⟨l, R, hl, hR, hs⟩ := h
  obtain ⟨l', R', hl', hR', hs'⟩ := h'
  refine ⟨l ++ l', R * R', fun u hu => ?_, hR.mul hR', fun V hV => ?_⟩
  · rcases List.mem_append.mp hu with hu | hu
    exacts [hl u hu, hl' u hu]
  · rw [sumIdentity_101, addBound_14, hs V hV, hs' V hV, addBound_14, addBound_14, addBound_14, addBound_14,
      mulIdentity_151 hR hR']
    exact mul_mul_mul_comm _ _ _ _

theorem P.logBound_15 {D : IsPrimeTrdegCondition K} {S : Finset F} (hS : rootsInProof S) (h : P L Ω F (D + isAlgClosedIsLocalRing K S)) :
    P L Ω F D := by
  obtain ⟨l, R, hl, hR, hs⟩ := h
  refine ⟨l, S * R, hl, hS.mul hR, fun V hV => ?_⟩
  rw [hs V hV, addBound_14, addBound_14, addBound_14, mulIdentity_151 hS hR, mul_assoc]

theorem P.aevalIff : P L Ω F (0 : IsPrimeTrdegCondition K) :=
  ⟨[], 1, fun u hu => by simp at hu, oneMemOneOneNeZero, fun V _ => by
    rw [sumEqZero_5, zero_add, oneIdentity_51, oneIdentity_71]⟩

theorem P.evalIff_7 {u : F} (hu : AlgebraMapCondition_6 Ω [u]) : P L Ω F (isAlgClosedIsLocalRing K {1, u}) :=
  ⟨[u], 1, hu, oneMemOneOneNeZero, fun V _ => by
    rw [sumIdentity_94, sumEqZero_5, add_zero, addBound_14, oneIdentity_71, mul_one]⟩

theorem P.derivativeEqHahnSeries {a : F} (ha : a ≠ 0) : P L Ω F (isAlgClosedIsLocalRing K {a}) :=
  ⟨[], {a⁻¹}, fun u hu => by simp at hu, ⟨a⁻¹, by simp, inv_ne_zero ha⟩, fun V _ => by
    rw [sumEqZero_5, oneIdentity_51, addBound_14, supIdentity_11 (S := {a}) ⟨a, by simp, ha⟩,
      supIdentity_11 (S := {a⁻¹}) ⟨a⁻¹, by simp, inv_ne_zero ha⟩]
    simp [map_inv₀, ha]⟩

theorem unionEqMax_2 {S T : Finset F} (h : rootsInProof S) (h' : rootsInProof T) (V : ValuationSubring K) :
    logHeightLeFinrank_2 (isAlgClosedIsLocalRing K (S ∪ T)) V = max (logHeightLeFinrank_2 (isAlgClosedIsLocalRing K S) V) (logHeightLeFinrank_2 (isAlgClosedIsLocalRing K T) V) := by
  rw [supIdentity_11 (memUnionLeft h), supIdentity_11 h, supIdentity_11 h', Finset.sup_union]

theorem readCondition_15 {a b : F} (ha : a ≠ 0) :
    ReadCondition L Ω (isAlgClosedIsLocalRing K {a, b}) (isAlgClosedIsLocalRing K {a} + isAlgClosedIsLocalRing K {1, b / a}) := fun V _ => by
  have hvImpl : V.valuation (algebraMap F K a) ≠ 0 := by simp [ha]
  rw [addBound_14, maxIdentity_8, supIdentity_11 (S := {a, b}) ⟨a, by simp, ha⟩, supIdentity_11 (S := {a}) ⟨a, by simp, ha⟩]
  simp only [Finset.sup_insert, Finset.sup_singleton, map_div₀]
  rw [mul_max, mul_one, mul_div_cancel₀ _ hvImpl]

theorem readCondition_13 {A B C : Finset F} (hA : rootsInProof A) (hB : rootsInProof B) (hC : rootsInProof C) :
    ReadCondition L Ω (isAlgClosedIsLocalRing K (A ∪ B ∪ C) + isAlgClosedIsLocalRing K (A * B ∪ B * C ∪ C * A))
      (isAlgClosedIsLocalRing K (A ∪ B) + isAlgClosedIsLocalRing K (B ∪ C) + isAlgClosedIsLocalRing K (C ∪ A)) := fun V _ => by
  rw [addBound_14, addBound_14, addBound_14, unionEqMax_2 (memUnionLeft hA) hC, unionEqMax_2 hA hB,
    unionEqMax_2 (memUnionLeft (hA.mul hB)) (hC.mul hA), unionEqMax_2 (hA.mul hB) (hB.mul hC),
    unionEqMax_2 hB hC, unionEqMax_2 hC hA, mulIdentity_151 hA hB, mulIdentity_151 hB hC, mulIdentity_151 hC hA]
  exact triImpl _ _ _

theorem Q : ∀ T : Finset F, 0 ∉ T → T.Nonempty →
    (∀ a ∈ T, ∀ b ∈ T, a ≠ b → P L Ω F (isAlgClosedIsLocalRing K {1, b / a})) → P L Ω F (isAlgClosedIsLocalRing K T) := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
  intro h0 hNeInProof H
  have sub : ∀ S ⊂ T, S.Nonempty → P L Ω F (isAlgClosedIsLocalRing K S) := fun S hS hSn =>
    ih S hS (fun h => h0 (hS.subset h)) hSn
      (fun a ha b hb hab => H a (hS.subset ha) b (hS.subset hb) hab)
  obtain ⟨a, ha⟩ := hNeInProof
  have ha0 : a ≠ 0 := fun e => h0 (e ▸ ha)
  by_cases h1 : T.erase a = ∅
  · have hT : T = {a} := by
      ext z
      simp only [Finset.mem_singleton]
      constructor
      · intro hz
        by_contra hza
        have : z ∈ T.erase a := Finset.mem_erase.mpr ⟨hza, hz⟩
        rw [h1] at this
        simp at this
      · rintro rfl
        exact ha
    rw [hT]
    exact P.derivativeEqHahnSeries ha0
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr h1
  have hba : b ≠ a := Finset.ne_of_mem_erase hb
  have hbT : b ∈ T := Finset.mem_of_mem_erase hb
  have hb0Impl : b ≠ 0 := fun e => h0 (e ▸ hbT)
  by_cases h2 : (T.erase a).erase b = ∅
  · have hT : T = {a, b} := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        by_contra hz'
        push Not at hz'
        have : z ∈ (T.erase a).erase b :=
          Finset.mem_erase.mpr ⟨hz'.2, Finset.mem_erase.mpr ⟨hz'.1, hz⟩⟩
        rw [h2] at this
        simp at this
      · rintro (rfl | rfl)
        exacts [ha, hbT]
    rw [hT]
    exact ((P.derivativeEqHahnSeries ha0).add (H a ha b hbT hba.symm)).congr
      fun V hV => (readCondition_15 ha0 V hV).symm
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr h2
  have hcb : c ≠ b := Finset.ne_of_mem_erase hc
  have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
  have hcTImpl : c ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
  set C := (T.erase a).erase b with hC
  have hsub : C ⊆ T := fun z hz => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
  have hT : T = {a} ∪ {b} ∪ C := by
    ext z
    simp only [Finset.mem_union, Finset.mem_singleton, hC, Finset.mem_erase]
    constructor
    · intro hz
      by_cases hza : z = a
      · exact Or.inl (Or.inl hza)
      by_cases hzb : z = b
      · exact Or.inl (Or.inr hzb)
      exact Or.inr ⟨hzb, hza, hz⟩
    · rintro ((rfl | rfl) | ⟨-, -, hz⟩)
      exacts [ha, hbT, hz]
  have hAuxBnd : rootsInProof ({a} : Finset F) := ⟨a, by simp, ha0⟩
  have powBoundInProof_14 : rootsInProof ({b} : Finset F) := ⟨b, by simp, hb0Impl⟩
  have mulIdentityNatAbs_2 : rootsInProof C := ⟨c, hc, fun e => h0 (e ▸ hcTImpl)⟩
  have s1 : {a} ∪ {b} ⊂ T := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨c, hcTImpl, ?_⟩
    · intro z hz
      simp only [Finset.mem_union, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [ha, hbT]
    · simp [hca, hcb]
  have s2 : {b} ∪ C ⊂ T := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨a, ha, ?_⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · rw [Finset.mem_singleton.mp hz]; exact hbT
      · exact hsub hz
    · simp [hC, hba.symm]
  have s3Impl : C ∪ {a} ⊂ T := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨b, hbT, ?_⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · exact hsub hz
      · rw [Finset.mem_singleton.mp hz]; exact ha
    · simp [hC, hba]
  have colIdentityMemValuationSubring := sub _ s1 ⟨a, by simp⟩
  have BinaryPolynomialImpl := sub _ s2 ⟨b, by simp⟩
  have subIff := sub _ s3Impl ⟨a, by simp⟩
  have e := readCondition_13 (K := K) (L := L) (Ω := Ω) hAuxBnd powBoundInProof_14 mulIdentityNatAbs_2
  rw [← hT] at e
  exact P.logBound_15 (memUnionLeft (memUnionLeft (hAuxBnd.mul powBoundInProof_14))) (((colIdentityMemValuationSubring.add BinaryPolynomialImpl).add subIff).congr
    fun V hV => (e V hV).symm)

end Closed

section MvPolynomialPolynomialConstBallData

variable {y : F}

theorem algebraMapNeZero_4 (hy : AlgebraMapCondition_6 Ω [y]) {α β : Ω} (hα : α ≠ 0) :
    algebraMap Ω F α * y + algebraMap Ω F β ≠ 0 := by
  intro h
  have hα' : algebraMap Ω F α ≠ 0 := (map_ne_zero _).mpr hα
  apply hy y (List.mem_singleton_self y) (-β / α)
  rw [map_div₀, map_neg, eq_div_iff hα']
  linear_combination h

theorem algebraMapInProof_7 (hy : AlgebraMapCondition_6 Ω [y]) {α β γ δ : Ω} (hα : α ≠ 0) (hd : α * δ - β * γ ≠ 0) :
    AlgebraMapCondition_6 Ω [(algebraMap Ω F γ * y + algebraMap Ω F δ) /
      (algebraMap Ω F α * y + algebraMap Ω F β)] := by
  intro w hw c hc
  rw [List.mem_singleton.mp hw, div_eq_iff (algebraMapNeZero_4 hy hα)] at hc
  by_cases h : γ - c * α = 0
  · have hγ : algebraMap Ω F γ - algebraMap Ω F c * algebraMap Ω F α = 0 := by
      rw [← map_mul, ← map_sub, h, map_zero]
    have h2 : algebraMap Ω F (δ - c * β) = 0 := by
      rw [map_sub, map_mul]
      linear_combination hc - y * hγ
    have h3 : δ - c * β = 0 := (map_eq_zero_iff _ (algebraMap Ω F).injective).mp h2
    exact hd (by linear_combination α * h3 - β * h)
  · have hNeInProof : algebraMap Ω F γ - algebraMap Ω F c * algebraMap Ω F α ≠ 0 := by
      rw [← map_mul, ← map_sub]; exact (map_ne_zero _).mpr h
    apply hy y (List.mem_singleton_self y) ((c * β - δ) / (γ - c * α))
    rw [map_div₀, map_sub, map_sub, map_mul, map_mul, eq_div_iff hNeInProof]
    linear_combination hc

def S (c : Ω) : Finset (Ω × Ω) := {(1, 0), (1, -1), (c, -(2 * c)), (c, -(3 * c))}

def r (y : F) (p : Ω × Ω) : F := algebraMap Ω F p.1 * y + algebraMap Ω F p.2

theorem valueNeZero_496 {c : Ω} (hc : c ≠ 0) : ∀ p ∈ S c, p.1 ≠ 0 := by
  intro p hp
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp [hc]

theorem mulNeZero_19 [CharZero Ω] {c : Ω} (hc : c ≠ 0) :
    ∀ p ∈ S c, ∀ q ∈ S c, p ≠ q → p.1 * q.2 - p.2 * q.1 ≠ 0 := by
  intro p hp q hq hpq
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hpq | (intro h; ring_nf at h; simp_all)

theorem coeffIff {c : Ω} {a : F}
    (ha : a ∈ ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F)) :
    ∃ p ∈ S c, a = r y p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨(1, 0), by simp [S], by simp [r]⟩
  · exact ⟨(1, -1), by simp [S], by simp [r, sub_eq_add_neg]⟩
  · exact ⟨(c, -(2 * c)), by simp [S], by
    simp only [r, map_mul, map_neg, map_ofNat]; ring⟩
  · exact ⟨(c, -(3 * c)), by simp [S], by
    simp only [r, map_mul, map_neg, map_ofNat]; ring⟩

variable [IsAlgClosed K]

theorem readConditionAlgebraMap {c : Ω}
    (hN : rootsInProof ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F)) :
    ReadCondition L Ω (isAlgClosedIsLocalRing K ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F))
      (isAlgClosedIsLocalRing K {1, algebraMap Ω F c} + isAlgClosedIsLocalRing K {1, y}) := fun V _ => by
  rw [addBound_14, maxIdentity_8, maxIdentity_8, supIdentity_11 hN]
  simp only [Finset.sup_insert, Finset.sup_singleton, map_mul, map_sub, map_one, map_ofNat]
  set X := algebraMap F K y
  have hB : max (V.valuation (X - 2)) (V.valuation (X - 3)) = max 1 (V.valuation X) := by
    rw [filterEqOne V (X - 2) (X - 3) (by ring), maxIdentity_122 V (X - 1) (X - 2) (by ring),
      maxIdentity_122 V X (X - 1) rfl]
  rw [← max_assoc, filterEqOne V X (X - 1) rfl, ← mul_max, hB, max_mul, one_mul]

theorem evalIffAlgebraMap [CharZero Ω] (hy : AlgebraMapCondition_6 Ω [y]) (u : F) : P L Ω F (isAlgClosedIsLocalRing K {1, u}) := by
  by_cases hu : AlgebraMapCondition_6 Ω [u]
  · exact P.evalIff_7 hu
  obtain ⟨c, rfl⟩ : ∃ c : Ω, u = algebraMap Ω F c := by
    by_contra hc
    push Not at hc
    exact hu fun w hw c => by rw [List.mem_singleton.mp hw]; exact hc c
  by_cases hc : c = 0
  · subst hc
    refine P.aevalIff.congr fun V _ => ?_
    rw [oneIdentity_51, maxIdentity_8]
    simp
  have h0 : (0 : F) ∉
      ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F) :=
    fun h => by
      obtain ⟨p, hp, e⟩ := coeffIff h
      exact algebraMapNeZero_4 hy (valueNeZero_496 hc p hp) e.symm
  have hN : rootsInProof ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F) :=
    ⟨y, by simp, fun e => h0 (by rw [← e]; simp)⟩
  have hQ := Q (L := L) (K := K) _ h0 ⟨y, by simp⟩ fun a ha b hb hab => by
    obtain ⟨p, hp, rfl⟩ := coeffIff ha
    obtain ⟨q, hq, rfl⟩ := coeffIff hb
    have hpq : p ≠ q := fun e => hab (e ▸ rfl)
    exact P.evalIff_7 (algebraMapInProof_7 hy (valueNeZero_496 hc p hp) (mulNeZero_19 hc p hp q hq hpq))
  exact P.logBound_15 (oneNeZeroInProof_2 y) (hQ.congr (readConditionAlgebraMap hN))

theorem readConditionErase {T : Finset F} (hT : rootsInProof T) : ReadCondition L Ω (isAlgClosedIsLocalRing K (T.erase 0)) (isAlgClosedIsLocalRing K T) :=
  fun V _ => by
  obtain ⟨s, hs, h0⟩ := hT
  rw [supIdentity_11 (S := T.erase 0) ⟨s, Finset.mem_erase.mpr ⟨h0, hs⟩, h0⟩, supIdentity_11 (S := T) ⟨s, hs, h0⟩]
  apply le_antisymm (Finset.sup_mono (Finset.erase_subset _ _))
  refine Finset.sup_le fun z hz => ?_
  by_cases hz0Impl : z = 0
  · simp [hz0Impl]
  · exact Finset.le_sup (f := fun s => V.valuation (algebraMap F K s))
      (Finset.mem_erase.mpr ⟨hz0Impl, hz⟩)

end MvPolynomialPolynomialConstBallData

end unfoldClosed_2

theorem unfoldClosed_2 : SubFramesCondition := by
  unfold SubFramesCondition AddSubmonoidEvalCondition ArithmeticCondition_27
  intro L Ω K _ _ _ _ _ t x hL hx F _ _ _ _ y hy T hT
  have := hx.closed
  have : CharZero L := hL.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have hm : AlgebraMapCondition_6 Ω [y] := memSingletonAlgebraMapApply hx hy
  have hNeInProof : (T.erase 0).Nonempty :=
    let ⟨s, hs, h0⟩ := hT
    ⟨s, Finset.mem_erase.mpr ⟨h0, hs⟩⟩
  have hQ := unfoldClosed_2.Q (L := L) (Ω := Ω) (K := K) (T.erase 0) (by simp) hNeInProof
    fun a _ b _ _ => unfoldClosed_2.evalIffAlgebraMap hm (b / a)
  obtain ⟨l, R, hl, hR, hs⟩ := hQ.congr (unfoldClosed_2.readConditionErase hT)
  exact ⟨l, R, hl, hR, hs⟩

end Arithmetic.Parshin.LatticeChernInequality
