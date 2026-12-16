import P.PointedCurveHeights.DiscFormComparison.BaseChange
import P.PointedCurveHeights.PointedCurveNormalForms.Preimage

noncomputable section

open scoped LaurentSeries TensorProduct

namespace Arithmetic.MilnorWood.DiscFormComparison.LinearIndepOnIffMemSpanImageIffTheory
open GenusImpl GenusImpl.BaseChange

variable {F : Type} [Field F]

theorem orderEqLeadingCoeff_2 {K : Type} [Field K] {x : K⸨X⸩} {n : ℤ} (hn : x.coeff n ≠ 0)
    (hlt : ∀ m < n, x.coeff m = 0) : x.order = n ∧ x.leadingCoeff = x.coeff n := by
  have hx : x ≠ 0 := by rintro rfl; exact hn (by simp)
  have h1 : x.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hn
  have h2 : x.order = n := by
    by_contra h
    have h3 := HahnSeries.leadingCoeff_ne_zero.2 hx
    rw [HahnSeries.leadingCoeff_eq] at h3
    exact h3 (hlt _ (lt_of_le_of_ne h1 h))
  exact ⟨h2, by rw [HahnSeries.leadingCoeff_eq, h2]⟩

theorem yNeOrder {K : Type} [Field K] {k : ℕ} {y : K⸨X⸩} (h : CoeffCondition_2 k y) :
    y ≠ 0 ∧ y.order = -k := by
  have h1 : y.coeff (-(k : ℤ)) ≠ 0 := by rw [h.1]; exact one_ne_zero
  exact ⟨fun h0 => h1 (by simp [h0]), (orderEqLeadingCoeff_2 h1 h.2).1⟩

theorem coeffConditionAlgebraMap (E : Type) [Field E] [Algebra F E] {k : ℕ} {y : F⸨X⸩} (h : CoeffCondition_2 k y) :
    CoeffCondition_2 k (y.map (algebraMap F E)) :=
  ⟨by simp [h.1], fun n hn => by simp [h.2 n hn]⟩

theorem finsuppIdentity_81 {K : Type} [Field K] (b : ℕ → K⸨X⸩) (l : ℕ →₀ K)
    (hb : ∀ k ∈ l.support, b k ≠ 0 ∧ (b k).order = -k) {k₀ : ℕ} (hk₀ : k₀ ∈ l.support)
    (hmax : ∀ k ∈ l.support, k ≤ k₀) :
    (Finsupp.linearCombination K b l).order = -k₀ ∧
      (Finsupp.linearCombination K b l).leadingCoeff = l k₀ * (b k₀).leadingCoeff := by
  classical
  have hcoeff : ∀ n, (Finsupp.linearCombination K b l).coeff n = ∑ k ∈ l.support, l k * (b k).coeff n := by
    intro n
    rw [Finsupp.linearCombination_apply, Finsupp.sum, HahnSeries.coeff_sum]
    simp [HahnSeries.coeff_smul]
  have hz : ∀ k ∈ l.support, ∀ n : ℤ, n < -(k : ℤ) → (b k).coeff n = 0 := fun k hk n hn =>
    HahnSeries.coeff_eq_zero_of_lt_order (by rw [(hb k hk).2]; exact hn)
  have htop : (Finsupp.linearCombination K b l).coeff (-(k₀ : ℤ)) = l k₀ * (b k₀).leadingCoeff := by
    rw [hcoeff, Finset.sum_eq_single k₀]
    · rw [HahnSeries.leadingCoeff_eq, (hb k₀ hk₀).2]
    · intro k hk hNeInProof
      have := hmax k hk
      rw [hz k hk _ (by omega), mul_zero]
    · intro h
      exact absurd hk₀ h
  have hlowImpl : ∀ m < -(k₀ : ℤ), (Finsupp.linearCombination K b l).coeff m = 0 := by
    intro m hm
    rw [hcoeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    have := hmax k hk
    rw [hz k hk m (by omega), mul_zero]
  have hNeInProof : l k₀ * (b k₀).leadingCoeff ≠ 0 :=
    mul_ne_zero (Finsupp.mem_support_iff.1 hk₀) (HahnSeries.leadingCoeff_ne_zero.2 (hb k₀ hk₀).1)
  obtain ⟨h1, h2⟩ := orderEqLeadingCoeff_2 (htop ▸ hNeInProof) hlowImpl
  exact ⟨h1, h2.trans htop⟩

theorem linearIndepOnInProof {K : Type} [Field K] (b : ℕ → K⸨X⸩) (P : Set ℕ)
    (hb : ∀ k ∈ P, b k ≠ 0 ∧ (b k).order = -k) : LinearIndepOn K b P := by
  rw [linearIndepOn_iff]
  intro l hl h0
  by_contra hNeInProof
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 hNeInProof
  have hb' : ∀ k ∈ l.support, b k ≠ 0 ∧ (b k).order = -k := fun k hk => hb k (hl hk)
  have h := (finsuppIdentity_81 b l hb' (l.support.max'_mem hs) (fun k hk => l.support.le_max' k hk)).2
  rw [h0, HahnSeries.leadingCoeff_zero] at h
  exact mul_ne_zero (Finsupp.mem_support_iff.1 (l.support.max'_mem hs))
    (HahnSeries.leadingCoeff_ne_zero.2 (hb' _ (l.support.max'_mem hs)).1) h.symm

theorem algebraMapIdentity_93 {K L : Type} [Field K] [Field L] [Algebra K L] (c : K) (y : L⸨X⸩) :
    algebraMap K L⸨X⸩ c * y = algebraMap K L c • y := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_mul_eq_smul]

theorem algebraMapIdentity_297 {K L : Type} [Field K] [Field L] [Algebra K L] (c : K) :
    algebraMap K L⸨X⸩ c = algebraMap K L c • (1 : L⸨X⸩) := by
  rw [← algebraMapIdentity_93, mul_one]

theorem algebraMapIdentity_7 {K : Type} [Field K] (c : K) (y : K⸨X⸩) : c • y = algebraMap K K⸨X⸩ c * y := by
  rw [algebraMapIdentity_93, Algebra.algebraMap_self, RingHom.id_apply]

theorem aMembership_45 {A : Subalgebra F F⸨X⸩} (c : F) {a : F⸨X⸩} (ha : a ∈ A) : c • a ∈ A := by
  have := A.mul_mem (A.algebraMap_mem c) ha
  rwa [algebraMapIdentity_93, Algebra.algebraMap_self, RingHom.id_apply] at this

def OrderCondition_5 (A : Subalgebra F F⸨X⸩) (k : ℕ) : Prop := ∃ a ∈ A, a ≠ 0 ∧ a.order = -k

open Classical in
def orderConditionLeadingCoeff (A : Subalgebra F F⸨X⸩) (k : ℕ) : F⸨X⸩ :=
  if h : OrderCondition_5 A k then (h.choose.leadingCoeff)⁻¹ • h.choose else 0

theorem aMembership_31 (A : Subalgebra F F⸨X⸩) (k : ℕ) : orderConditionLeadingCoeff A k ∈ A := by
  unfold orderConditionLeadingCoeff
  split_ifs with h
  · exact aMembership_45 _ h.choose_spec.1
  · exact zero_mem _

theorem coeffCondition_44 {A : Subalgebra F F⸨X⸩} {k : ℕ} (h : OrderCondition_5 A k) :
    CoeffCondition_2 k (orderConditionLeadingCoeff A k) := by
  obtain ⟨-, hNeInProof, hordImpl⟩ := h.choose_spec
  have hlc : h.choose.coeff (-(k : ℤ)) = h.choose.leadingCoeff := by rw [HahnSeries.leadingCoeff_eq, hordImpl]
  have hLeadingCoeffNeLeadingCoeffNeZero : h.choose.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.2 hNeInProof
  simp only [orderConditionLeadingCoeff, h, ↓reduceDIte]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_smul, hlc, smul_eq_mul, inv_mul_cancel₀ hLeadingCoeffNeLeadingCoeffNeZero]
  · rw [HahnSeries.coeff_smul, HahnSeries.coeff_eq_zero_of_lt_order (by rw [hordImpl]; exact hn), smul_zero]

theorem xMemSubmodule_12 {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {x : F⸨X⸩} (hx : x ∈ A) :
    x ∈ Submodule.span F (orderConditionLeadingCoeff A '' {k | OrderCondition_5 A k}) := by
  suffices h : ∀ N : ℕ, ∀ x ∈ A, (-x.order).toNat = N →
      x ∈ Submodule.span F (orderConditionLeadingCoeff A '' {k | OrderCondition_5 A k}) from h _ x hx rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hx hN
  by_cases hx0 : x = 0
  · rw [hx0]
    exact zero_mem _
  have hxo := hA x hx
  have hordImpl : x.order = -N := by omega
  have hP : OrderCondition_5 A N := ⟨x, hx, hx0, hordImpl⟩
  obtain ⟨hm1, hm2Impl⟩ := coeffCondition_44 hP
  have hy : x - x.leadingCoeff • orderConditionLeadingCoeff A N ∈ A :=
    sub_mem hx (aMembership_45 _ (aMembership_31 A N))
  have hmem : x.leadingCoeff • orderConditionLeadingCoeff A N ∈ Submodule.span F (orderConditionLeadingCoeff A '' {k | OrderCondition_5 A k}) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨N, hP, rfl⟩)
  suffices hysImpl : x - x.leadingCoeff • orderConditionLeadingCoeff A N ∈
      Submodule.span F (orderConditionLeadingCoeff A '' {k | OrderCondition_5 A k}) by
    simpa using add_mem hysImpl hmem
  set y := x - x.leadingCoeff • orderConditionLeadingCoeff A N with hydef
  by_cases hy0 : y = 0
  · rw [hy0]
    exact zero_mem _
  have hcoefImpl : ∀ n ≤ -(N : ℤ), y.coeff n = 0 := by
    intro n hn
    rw [hydef, HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
    rcases hn.lt_or_eq with h | rfl
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (hordImpl ▸ h), hm2Impl n h, mul_zero, sub_zero]
    · rw [hm1, mul_one, HahnSeries.leadingCoeff_eq, hordImpl, sub_self]
  have hlt : -(N : ℤ) < y.order := by
    by_contra h
    push Not at h
    have h3 := HahnSeries.leadingCoeff_ne_zero.2 hy0
    rw [HahnSeries.leadingCoeff_eq] at h3
    exact h3 (hcoefImpl _ h)
  have hyo := hA y hy
  exact ih _ (by omega) y hy rfl

theorem algebraMapMembership_15 (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {a : F⸨X⸩} (ha : a ∈ A) :
    a.map (algebraMap F E) ∈ extend A E :=
  Algebra.subset_adjoin ⟨a, ha, rfl⟩

theorem fMemSubmodule_16 (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {f : E⸨X⸩}
    (hf : f ∈ extend A E) :
    f ∈ Submodule.span E ((fun a : F⸨X⸩ => a.map (algebraMap F E)) '' (A : Set F⸨X⸩)) := by
  set S := Submodule.span E ((fun a : F⸨X⸩ => a.map (algebraMap F E)) '' (A : Set F⸨X⸩))
  have hgen : ∀ a ∈ A, a.map (algebraMap F E) ∈ S := fun a ha => Submodule.subset_span ⟨a, ha, rfl⟩
  have hmul : ∀ x ∈ S, ∀ a ∈ A, x * a.map (algebraMap F E) ∈ S := by
    intro x hx a ha
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      show b.map (algebraMap F E) * a.map (algebraMap F E) ∈ S
      rw [← arithmeticGenusEq, ← arithmeticGenusEq, ← map_mul]
      exact hgen _ (A.mul_mem hb ha)
    | zero => rw [zero_mul]; exact zero_mem _
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul c y _ hy =>
      rw [algebraMapIdentity_7, mul_assoc, ← algebraMapIdentity_7]
      exact Submodule.smul_mem _ c hy
  have hWithTopIdentity_3 : ∀ y ∈ S, ∀ x ∈ S, x * y ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, rfl⟩ := hz
      exact fun x hx => hmul x hx a ha
    | zero => intro x _; rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => intro x hx; rw [mul_add]; exact add_mem (hy x hx) (hz x hx)
    | smul c y _ hy =>
      intro x hx
      rw [algebraMapIdentity_7, mul_left_comm, ← algebraMapIdentity_7]
      exact Submodule.smul_mem _ c (hy x hx)
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact hgen a ha
  | algebraMap c =>
    rw [algebraMapIdentity_297, Algebra.algebraMap_self, RingHom.id_apply]
    refine Submodule.smul_mem _ c ?_
    have := hgen 1 A.one_mem
    rwa [← arithmeticGenusEq, map_one] at this
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact hWithTopIdentity_3 y hy x hx

theorem fMemSubmodule_18 (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩}
    (hA : ∀ f ∈ A, f.order ≤ 0) {f : E⸨X⸩} (hf : f ∈ extend A E) :
    f ∈ Submodule.span E ((fun k => (orderConditionLeadingCoeff A k).map (algebraMap F E)) '' {k | OrderCondition_5 A k}) := by
  refine Submodule.span_le.2 (fun y hy => ?_) (fMemSubmodule_16 E hf)
  obtain ⟨a, ha, rfl⟩ := hy
  have := algebraMapMemSubmodule (algebraMap F E) (xMemSubmodule_12 hA ha)
  rwa [Set.image_image] at this

theorem valuationEqExp (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {f : E⸨X⸩} (hf : f ∈ extend A E) (rEqZero : f ≠ 0) : ∃ a ∈ A, a ≠ 0 ∧ a.order = f.order := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination E).1 (fMemSubmodule_18 E hA hf)
  have hNeInProof : l ≠ 0 := by rintro rfl; exact rEqZero (by simp)
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 hNeInProof
  have hb : ∀ k ∈ l.support, (orderConditionLeadingCoeff A k).map (algebraMap F E) ≠ 0 ∧
      ((orderConditionLeadingCoeff A k).map (algebraMap F E)).order = -k := fun k hk =>
    yNeOrder (coeffConditionAlgebraMap E (coeffCondition_44 (hl hk)))
  have h := (finsuppIdentity_81 _ l hb (l.support.max'_mem hs) (fun k hk => l.support.le_max' k hk)).1
  have hm := yNeOrder (coeffCondition_44 (hl (l.support.max'_mem hs)))
  exact ⟨_, aMembership_31 A _, hm.1, hm.2.trans h.symm⟩

theorem coeffConditionMemSubmodule (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) :
    ∃ (P : Set ℕ) (e : ℕ → F⸨X⸩), (∀ k ∈ P, e k ∈ A ∧ CoeffCondition_2 k (e k)) ∧
      ∀ f ∈ extend A E, f ∈ Submodule.span E ((fun k => (e k).map (algebraMap F E)) '' P) :=
  ⟨{k | OrderCondition_5 A k}, orderConditionLeadingCoeff A, fun k hk => ⟨aMembership_31 A k, coeffCondition_44 hk⟩,
    fun _ hf => fMemSubmodule_18 E hA hf⟩

def toFunAlgebraMap_2 (L : Type) [Field L] [Algebra F L] : F⸨X⸩ →ₐ[F] L⸨X⸩ :=
  { toFunAlgebraMap (algebraMap F L) with
    commutes' := fun c => by
      change (algebraMap F F⸨X⸩ c).map (algebraMap F L) = _
      rw [algebraMapIdentity_297, algebraMapIdentity_297, submoduleSystemIdentity_3, Algebra.algebraMap_self,
        RingHom.id_apply, ← arithmeticGenusEq, map_one] }

theorem toSMulInProof (E L : Type) [Field E] [Field L] [Algebra F E] [Algebra F L] [Algebra E L]
    [IsScalarTower F E L] :
    @IsScalarTower F E L⸨X⸩ Algebra.toSMul (Algebra.toSMul (R := E)) (Algebra.toSMul (R := F)) :=
  IsScalarTower.of_algebraMap_eq (R := F) (S := E) (A := L⸨X⸩) fun c : F => by
    rw [algebraMapIdentity_297 (L := L) c, algebraMapIdentity_297 (L := L) (algebraMap F E c),
      ← IsScalarTower.algebraMap_apply]

def liftOfId (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] : E ⊗[F] A →ₐ[E] E⸨X⸩ :=
  haveI := toSMulInProof (F := F) E E
  Algebra.TensorProduct.lift (Algebra.ofId E E⸨X⸩) ((toFunAlgebraMap_2 E).comp A.val) fun _ _ => Commute.all _ _

theorem algebraMapIdentity_58 (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] (c : E) (a : A) :
    liftOfId A E (c ⊗ₜ a) = c • a.1.map (algebraMap F E) := by
  have := toSMulInProof (F := F) E E
  rw [liftOfId, Algebra.TensorProduct.lift_tmul]
  change algebraMap E E⸨X⸩ c * (a.1.map (algebraMap F E)) = _
  rw [algebraMapIdentity_93, Algebra.algebraMap_self, RingHom.id_apply]

theorem rangeIdentity_85 (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] :
    (liftOfId A E).range = extend A E := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rintro _ ⟨x, rfl⟩
    change liftOfId A E x ∈ extend A E
    induction x with
    | tmul c a =>
      rw [algebraMapIdentity_58, algebraMapIdentity_7]
      exact mul_mem (Subalgebra.algebraMap_mem _ c) (algebraMapMembership_15 E a.2)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨1 ⊗ₜ ⟨a, ha⟩, by change liftOfId A E _ = _; rw [algebraMapIdentity_58, one_smul]⟩

theorem subalgebraCoeSmulEq {A : Subalgebra F F⸨X⸩} (c : F) (a : A) : ((c • a : A) : F⸨X⸩) = c • (a : F⸨X⸩) := by
  rw [Subalgebra.coe_smul, Algebra.smul_def, algebraMapIdentity_93, Algebra.algebraMap_self, RingHom.id_apply]

def orderCondition_3 (A : Subalgebra F F⸨X⸩) : {k // OrderCondition_5 A k} → A :=
  fun k => ⟨orderConditionLeadingCoeff A k, aMembership_31 A k⟩

theorem linearIndependentOrderCondition (A : Subalgebra F F⸨X⸩) : LinearIndependent F (orderCondition_3 A) := by
  have hli : LinearIndepOn F (orderConditionLeadingCoeff A) {k | OrderCondition_5 A k} :=
    linearIndepOnInProof _ _ fun k hk => yNeOrder (coeffCondition_44 hk)
  intro l l' h
  apply hli
  have hvalImpl : ∀ m : {k // OrderCondition_5 A k} →₀ F, ((Finsupp.linearCombination F (orderCondition_3 A) m : A) : F⸨X⸩) =
      Finsupp.linearCombination F (fun k : {k // OrderCondition_5 A k} => orderConditionLeadingCoeff A k) m := by
    intro m
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
      AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [subalgebraCoeSmulEq]
    rfl
  exact (hvalImpl l).symm.trans ((congrArg Subtype.val h).trans (hvalImpl l'))

theorem topLeSubmodule_10 {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) :
    ⊤ ≤ Submodule.span F (Set.range (orderCondition_3 A)) := by
  rintro ⟨x, hx⟩ -
  have key : ∀ y ∈ Submodule.span F (orderConditionLeadingCoeff A '' {k | OrderCondition_5 A k}),
      ∃ hy : y ∈ A, (⟨y, hy⟩ : A) ∈ Submodule.span F (Set.range (orderCondition_3 A)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, hk, rfl⟩ := hz
      exact ⟨aMembership_31 A k, Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩⟩
    | zero => exact ⟨zero_mem _, zero_mem _⟩
    | add y z _ _ hy hz =>
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨hz1Impl, hz2⟩ := hz
      exact ⟨add_mem hy1 hz1Impl, add_mem hy2 hz2⟩
    | smul c y _ hy =>
      obtain ⟨hy1, hy2⟩ := hy
      refine ⟨aMembership_45 c hy1, ?_⟩
      have h := Submodule.smul_mem _ c hy2
      convert h using 1
      exact Subtype.ext (subalgebraCoeSmulEq c ⟨y, hy1⟩).symm
  exact (key x (xMemSubmodule_12 hA hx)).2

theorem injectiveInProof_46 {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) (E : Type) [Field E]
    [Algebra F E] : Function.Injective (liftOfId A E) := by
  set bAImpl := Module.Basis.mk (linearIndependentOrderCondition A) (topLeSubmodule_10 hA)
  set BtImpl := Algebra.TensorProduct.basis E bAImpl
  set w : {k // OrderCondition_5 A k} → E⸨X⸩ := fun k => (orderConditionLeadingCoeff A k).map (algebraMap F E)
  have hli : LinearIndependent E w :=
    linearIndepOnInProof (fun k => (orderConditionLeadingCoeff A k).map (algebraMap F E)) {k | OrderCondition_5 A k}
      fun k hk => yNeOrder (coeffConditionAlgebraMap E (coeffCondition_44 hk))
  have hφ : ∀ x, liftOfId A E x = Finsupp.linearCombination E w (BtImpl.repr x) := by
    intro x
    conv_lhs => rw [← BtImpl.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.TensorProduct.basis_apply, Module.Basis.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      algebraMapIdentity_58]
    rfl
  intro x y h
  apply BtImpl.repr.injective
  apply hli
  rw [← hφ, ← hφ, h]

theorem algebraMapIdentity_108 {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E L : Type} [Field E] [Field L]
    [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L] (ι : A →ₐ[F] L⸨X⸩) :
    ∃ ι' : extend A E →ₐ[E] L⸨X⸩, ∀ a : A, ι' ⟨a.1.map (algebraMap F E), algebraMapMembership_15 E a.2⟩ = ι a := by
  have := toSMulInProof (F := F) E L
  set ψ : E ⊗[F] A →ₐ[E] L⸨X⸩ := Algebra.TensorProduct.lift (Algebra.ofId E L⸨X⸩) ι fun _ _ => Commute.all _ _
  set e := AlgEquiv.ofInjective (liftOfId A E) (injectiveInProof_46 hA E)
  refine ⟨(ψ.comp e.symm.toAlgHom).comp
    (Subalgebra.equivOfEq _ _ (rangeIdentity_85 A E).symm).toAlgHom, fun a => ?_⟩
  have he : (Subalgebra.equivOfEq _ _ (rangeIdentity_85 A E).symm ⟨a.1.map (algebraMap F E), algebraMapMembership_15 E a.2⟩) =
      e (1 ⊗ₜ a) := by
    apply Subtype.ext
    change a.1.map (algebraMap F E) = liftOfId A E (1 ⊗ₜ a)
    rw [algebraMapIdentity_58, one_smul]
  change ψ (e.symm (Subalgebra.equivOfEq _ _ (rangeIdentity_85 A E).symm _)) = _
  rw [he, e.symm_apply_apply]
  change Algebra.TensorProduct.lift (Algebra.ofId E L⸨X⸩) ι (fun _ _ => Commute.all _ _) (1 ⊗ₜ a) = ι a
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

end Arithmetic.MilnorWood.DiscFormComparison.LinearIndepOnIffMemSpanImageIffTheory
