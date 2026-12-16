import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm
import P.PointedCurveHeights.PointedCurveNormalForms.Preimage
import P.PointedCurveHeights.PointedCurveNormalForms.AdjoinIdentity

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.FinsuppWeightTheory

open MvPolynomialPolynomialConstBallData

def CoeffCondition_18 {A : Type} [CommRing A] (p : ℕ) (x : A⸨X⸩) : Prop := ∀ n < -(p : ℤ), x.coeff n = 0

section ArithmeticCardConditionCarrier

variable {A : Type} [CommRing A] {p q : ℕ} {x y : A⸨X⸩}

theorem CoeffCondition_18.mono (h : CoeffCondition_18 p x) (hpq : p ≤ q) : CoeffCondition_18 q x :=
  fun n hn => h n (by omega)

theorem CoeffCondition_18.add (hx : CoeffCondition_18 p x) (hy : CoeffCondition_18 p y) : CoeffCondition_18 p (x + y) :=
  fun n hn => by rw [HahnSeries.coeff_add, hx n hn, hy n hn, add_zero]

theorem CoeffCondition_18.intermediateFieldGt (hx : CoeffCondition_18 p x) (hy : CoeffCondition_18 p y) : CoeffCondition_18 p (x - y) :=
  fun n hn => by rw [HahnSeries.coeff_sub, hx n hn, hy n hn, sub_zero]

theorem CoeffCondition_18.mprInProof {α : Type} (s : Finset α) (f : α → A⸨X⸩) (h : ∀ i ∈ s, CoeffCondition_18 p (f i)) :
    CoeffCondition_18 p (∑ i ∈ s, f i) :=
  fun n hn => by rw [HahnSeries.coeff_sum]; exact Finset.sum_eq_zero fun i hi => h i hi n hn

theorem CoeffCondition_18.mul (hx : CoeffCondition_18 p x) (hy : CoeffCondition_18 q y) : CoeffCondition_18 (p + q) (x * y) := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ijImpl hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : ijImpl.1 < -(p : ℤ)
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by push_cast at hn; omega), mul_zero]

theorem existsCoeffCondition_2 (x : A⸨X⸩) : ∃ p, CoeffCondition_18 p x :=
  ⟨(-x.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

theorem CoeffCondition_18.map {B : Type} [CommRing B] (ρ : A →+* B) (h : CoeffCondition_18 p x) : CoeffCondition_18 p (x.map ρ) :=
  fun n hn => by rw [HahnSeries.map_coeff, h n hn, map_zero]

theorem coeffCondition_89 [Nontrivial A] {m : ℕ} {E : A⸨X⸩} (hE : CoeffCondition_2 m E)
    (h : CoeffCondition_18 (m + q) (E * y)) : CoeffCondition_18 q y := by
  intro n hn
  by_contra hNeInProof
  have hy0 : y ≠ 0 := fun h0 => hNeInProof (by rw [h0, HahnSeries.coeff_zero])
  have hE0 : E ≠ 0 := fun h0 => by
    have := hE.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact zero_ne_one this
  have hOrderIdentity_3 : E.order = -(m : ℤ) := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [hE.1]; exact one_ne_zero)) ?_
    by_contra hlt
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hE0) (hE.2 _ (lt_of_not_ge hlt))
  have hlead : E.leadingCoeff = 1 := by rw [HahnSeries.leadingCoeff_eq, hOrderIdentity_3, hE.1]
  have hordy : y.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hNeInProof
  have key := HahnSeries.coeff_mul_order_add_order E y
  rw [hlead, one_mul, h _ (by rw [hOrderIdentity_3]; push_cast; omega)] at key
  exact HahnSeries.leadingCoeff_ne_zero.mpr hy0 key.symm

end ArithmeticCardConditionCarrier

section MvPolynomialPolynomialConstBallData

variable {A : Type} [CommRing A] {g : ℕ} {C : MvPolynomialPolynomialConstBallData A g}

theorem coeffConditionMax (hC : C.IsAdmissibleImpl) (k : ℕ) : CoeffCondition_18 (max k (2 * g)) (C.f k) := by
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [FinsumInductionImageSubsetRangeTheory.coeffIdentity_42 hC (FinsumInductionImageSubsetRangeTheory.jNotMem hC (by omega))]
  split_ifs with h
  · omega
  · rfl

theorem xEqRange_2 (hC : C.IsAdmissibleImpl) {p : ℕ} {x : A⸨X⸩} (hx : x ∈ C.ring) (hp : CoeffCondition_18 p x) :
    x = ∑ l ∈ Finset.range (p + 1), x.coeff (-(l : ℤ)) • C.f l := by
  conv_lhs => rw [(FinsumInductionImageSubsetRangeTheory.valuationSubringAtPrimeIff hC x).1 hx]
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  rw [Function.mem_support] at hl
  exact hl (by rw [hp _ (by omega), zero_smul])

theorem xEqZero_27 (hC : C.IsAdmissibleImpl) {p : ℕ} {x : A⸨X⸩} (hx : x ∈ C.ring) (hp : CoeffCondition_18 p x)
    (h0 : ∀ l ≤ p, l ∉ C.cardLeDistBound → x.coeff (-(l : ℤ)) = 0) : x = 0 := by
  rw [xEqRange_2 hC hx hp]
  refine Finset.sum_eq_zero fun l hl => ?_
  by_cases hg : l ∈ C.cardLeDistBound
  · rw [hC.zero l hg, smul_zero]
  · rw [h0 l (by simp at hl; omega) hg, zero_smul]

theorem existsCoeffCondition_8 (hC : C.IsAdmissibleImpl) {m : ℕ} {E : A⸨X⸩} (hE : E ∈ C.ring) (hm : CoeffCondition_2 m E)
    {h : A⸨X⸩} (hh : h ∈ C.ring) : ∃ q ∈ C.ring, CoeffCondition_18 (m + 2 * g) (h - E * q) := by
  obtain ⟨p, hp⟩ := existsCoeffCondition_2 h
  induction p generalizing h with
  | zero => exact ⟨0, C.ring.zero_mem, by rw [mul_zero, sub_zero]; exact hp.mono (Nat.zero_le _)⟩
  | succ p ih =>
    by_cases hle : p + 1 ≤ m + 2 * g
    · exact ⟨0, C.ring.zero_mem, by rw [mul_zero, sub_zero]; exact hp.mono hle⟩
    set j := p + 1 - m
    have algebraMapInProof_166 : CoeffCondition_2 (p + 1) (E * C.f j) := by
      have := FinsumInductionImageSubsetRangeTheory.coeffCondition_2 hm (FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hC (j := j) (by omega))
      rwa [show m + j = p + 1 by omega] at this
    set c := h.coeff (-((p + 1 : ℕ) : ℤ))
    have hmem : h - c • (E * C.f j) ∈ C.ring :=
      C.ring.sub_mem hh (aMembership_4 C.ring c (C.ring.mul_mem hE (Algebra.subset_adjoin ⟨j, rfl⟩)))
    have valuationWithZero_4 : CoeffCondition_18 p (h - c • (E * C.f j)) := by
      intro n hn
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
      rcases lt_or_eq_of_le (show n ≤ -((p + 1 : ℕ) : ℤ) by push_cast; omega) with hlt | heq
      · rw [hp n hlt, algebraMapInProof_166.2 n hlt, mul_zero, sub_zero]
      · rw [heq, algebraMapInProof_166.1, mul_one, sub_self]
    obtain ⟨q, hq, hq'⟩ := ih hmem valuationWithZero_4
    refine ⟨q + c • C.f j, C.ring.add_mem hq (aMembership_4 C.ring c (Algebra.subset_adjoin ⟨j, rfl⟩)), ?_⟩
    have : h - E * (q + c • C.f j) = h - c • (E * C.f j) - E * q := by
      rw [algebraMapIdentity_7, algebraMapIdentity_7]; ring
    rw [this]; exact hq'

end MvPolynomialPolynomialConstBallData


section LinearAlgebra

theorem matrixNeZero_67 {K J σ : Type} [Field K] [Fintype J] [DecidableEq J] [Finite σ]
    (v : σ → J → K) :
    Submodule.span K (Set.range v) = ⊤ ↔ ∃ e : J → σ, (Matrix.of fun i j => v (e j) i).det ≠ 0 := by
  constructor
  · intro htop
    obtain ⟨κ, a, ha, hspanImpl, hli⟩ := exists_linearIndependent' K v
    have : Finite κ := Finite.of_injective a ha
    let _ : Fintype κ := Fintype.ofFinite κ
    rw [htop] at hspanImpl
    let b := Module.Basis.mk hli hspanImpl.ge
    have hcard : Fintype.card J = Fintype.card κ := by
      rw [← Module.finrank_fintype_fun_eq_card K, Module.finrank_eq_card_basis b]
    let eqv := Fintype.equivOfCardEq hcard
    refine ⟨a ∘ eqv, ?_⟩
    have linearIndependentInProof_54 : LinearIndependent K (Matrix.of fun i j => v ((a ∘ eqv) j) i).col := by
      have : (Matrix.of fun i j => v ((a ∘ eqv) j) i).col = (v ∘ a) ∘ eqv := by
        funext j i; simp [Matrix.col_apply]
      rw [this]; exact hli.comp eqv eqv.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp linearIndependentInProof_54)).ne_zero
  · rintro ⟨e, he⟩
    have hli : LinearIndependent K (v ∘ e) := by
      have h := Matrix.linearIndependent_cols_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr he))
      have : (Matrix.of fun i j => v (e j) i).col = v ∘ e := by funext j i; simp [Matrix.col_apply]
      rwa [this] at h
    have htop := hli.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_fintype_fun_eq_card])
    exact eq_top_iff.mpr (htop ▸ Submodule.span_mono (Set.range_comp_subset_range e v))

end LinearAlgebra

section Products

variable {A : Type} [CommRing A] {ι : Type}

def submoduleInProof_82 (D : ι → A⸨X⸩) (f : ℕ → A⸨X⸩) (l₀ : ι) (a b : ℕ) : Fin (a + 1) ⊕ (ι × Fin (b + 1)) → A⸨X⸩ :=
  Sum.elim (fun j => D l₀ * f j) fun p => D p.1 * f p.2

def imLmEqReLm (S : Finset ℕ) (P : ℕ) (x : A⸨X⸩) : {i : Fin (P + 1) // (i : ℕ) ∉ S} → A :=
  fun i => x.coeff (-((i : ℕ) : ℤ))

theorem submoduleIdentity_225 {B : Type} [CommRing B] (ρ : A →+* B) (D : ι → A⸨X⸩) (f : ℕ → A⸨X⸩) (l₀ : ι)
    (a b : ℕ) (s : Fin (a + 1) ⊕ (ι × Fin (b + 1))) :
    (submoduleInProof_82 D f l₀ a b s).map ρ = submoduleInProof_82 (fun l => (D l).map ρ) (fun j => (f j).map ρ) l₀ a b s := by
  rcases s with j | ⟨l, k⟩ <;> exact map_mul (BaseChange.toFunAlgebraMap ρ) _ _

def toFunMapAdd_24 (K : Type) [Field K] (S : Finset ℕ) (P : ℕ) :
    K⸨X⸩ →ₗ[K] ({i : Fin (P + 1) // (i : ℕ) ∉ S} → K) where
  toFun := imLmEqReLm S P
  map_add' x y := by funext i; simp [imLmEqReLm]
  map_smul' c x := by funext i; simp [imLmEqReLm]

end Products

theorem submoduleIffIdeal {K : Type} [Field K] {g : ℕ} {C : MvPolynomialPolynomialConstBallData K g} (hC : C.IsAdmissibleImpl) {ι : Type}
    [Fintype ι] (D : ι → K⸨X⸩) (hD : ∀ l, D l ∈ C.ring) (l₀ : ι) {m d : ℕ} (hm : CoeffCondition_2 m (D l₀))
    (hd : ∀ l, CoeffCondition_18 d (D l)) :
    Submodule.span K (Set.range fun s =>
      imLmEqReLm C.cardLeDistBound (m + (d + (m + 2 * g))) (submoduleInProof_82 D C.f l₀ (d + (m + 2 * g)) (m + 2 * g) s)) = ⊤ ↔
    Ideal.span (Set.range fun l => (⟨D l, hD l⟩ : C.ring)) = ⊤ := by
  classical
  set subfieldInProof := m + 2 * g with aevalPderiv_5
  set subgroupInProof_7 := d + subfieldInProof with subgroupInProof_124
  set P := m + subgroupInProof_7 with hP
  have hSubsetAdjoinIdentity_2 : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hSubmoduleEqBy_39 : ∀ s, submoduleInProof_82 D C.f l₀ subgroupInProof_7 subfieldInProof s ∈ C.ring := by
    rintro (j | ⟨l, k⟩)
    · exact C.ring.mul_mem (hD l₀) (hSubsetAdjoinIdentity_2 _)
    · exact C.ring.mul_mem (hD l) (hSubsetAdjoinIdentity_2 _)
  have hCoeffConditionEqBy_5 : ∀ s, CoeffCondition_18 P (submoduleInProof_82 D C.f l₀ subgroupInProof_7 subfieldInProof s) := by
    rintro (j | ⟨l, k⟩)
    · refine ((show CoeffCondition_18 m (D l₀) from hm.2).mul (coeffConditionMax hC j)).mono ?_
      have := j.2
      have : max (j : ℕ) (2 * g) ≤ subgroupInProof_7 := max_le (by omega) (by omega)
      omega
    · refine ((hd l).mul (coeffConditionMax hC k)).mono ?_
      have := k.2
      have : max (k : ℕ) (2 * g) ≤ subfieldInProof := max_le (by omega) (by omega)
      omega
  constructor
  · intro htop
    have h1 : toFunMapAdd_24 K C.cardLeDistBound P 1 ∈ Submodule.span K
        (Set.range fun s => imLmEqReLm C.cardLeDistBound P (submoduleInProof_82 D C.f l₀ subgroupInProof_7 subfieldInProof s)) := by
      rw [htop]; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 h1
    have hy0 : (1 : K⸨X⸩) - ∑ s, a s • submoduleInProof_82 D C.f l₀ subgroupInProof_7 subfieldInProof s = 0 := by
      refine xEqZero_27 hC (p := P) ?_ ?_ ?_
      · exact C.ring.sub_mem C.ring.one_mem
          (C.ring.sum_mem fun s _ => aMembership_4 C.ring _ (hSubmoduleEqBy_39 s))
      · refine CoeffCondition_18.intermediateFieldGt (fun n hn => ?_) (CoeffCondition_18.mprInProof _ _ fun s _ n hn => ?_)
        · have h : n ≠ 0 := by omega
          simp [HahnSeries.coeff_one, h]
        · rw [HahnSeries.coeff_smul, hCoeffConditionEqBy_5 s n hn, smul_zero]
      · intro l hl hg
        have := congrFun ha ⟨⟨l, by omega⟩, hg⟩
        simp only [Finset.sum_apply, Pi.smul_apply, toFunMapAdd_24, LinearMap.coe_mk, AddHom.coe_mk, imLmEqReLm,
          smul_eq_mul] at this
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
        simp only [HahnSeries.coeff_smul, smul_eq_mul]
        rw [this, sub_self]
    have honeImpl : (1 : C.ring) = ∑ s, algebraMap K C.ring (a s) * ⟨_, hSubmoduleEqBy_39 s⟩ := by
      apply Subtype.ext
      rw [Subalgebra.coe_one, AddSubmonoidClass.coe_finsetSum]
      refine (sub_eq_zero.mp hy0).trans (Finset.sum_congr rfl fun s _ => ?_)
      rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, algebraMapIdentity_7]
    rw [Ideal.eq_top_iff_one, honeImpl]
    refine Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ ?_
    rcases s with j | ⟨l, k⟩
    · have : (⟨submoduleInProof_82 D C.f l₀ subgroupInProof_7 subfieldInProof (Sum.inl j), hSubmoduleEqBy_39 _⟩ : C.ring) =
          ⟨D l₀, hD l₀⟩ * ⟨C.f j, hSubsetAdjoinIdentity_2 j⟩ := Subtype.ext rfl
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l₀, rfl⟩)
    · have : (⟨submoduleInProof_82 D C.f l₀ subgroupInProof_7 subfieldInProof (Sum.inr (l, k)), hSubmoduleEqBy_39 _⟩ : C.ring) =
          ⟨D l, hD l⟩ * ⟨C.f k, hSubsetAdjoinIdentity_2 k⟩ := Subtype.ext rfl
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)
  · intro htop
    have hspanImpl : ∀ x ∈ C.ring, CoeffCondition_18 P x →
        x ∈ Submodule.span K (Set.range (submoduleInProof_82 D C.f l₀ subgroupInProof_7 subfieldInProof)) := by
      intro x hx hxp
      have hxI : (⟨x, hx⟩ : C.ring) ∈ Ideal.span (Set.range fun l => (⟨D l, hD l⟩ : C.ring)) :=
        by rw [htop]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hxI
      have hc' : x = ∑ l, (c l : K⸨X⸩) * D l := by
        have := congrArg Subtype.val hc
        rw [AddSubmonoidClass.coe_finsetSum] at this
        exact this.symm
      choose q hq hqp using fun l => existsCoeffCondition_8 hC (hD l₀) hm (c l).2
      set Q := ∑ l, q l * D l with hQEqAdd
      have hXEqDivMulCancel : x = D l₀ * Q + ∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l := by
        rw [hc', hQEqAdd, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      have hNsmulMemIdentity : ∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l ∈
          Submodule.span K (Set.range (submoduleInProof_82 D C.f l₀ subgroupInProof_7 subfieldInProof)) := by
        refine Submodule.sum_mem _ fun l _ => ?_
        have hr := xEqRange_2 hC (C.ring.sub_mem (c l).2 (C.ring.mul_mem (hD l₀) (hq l))) (hqp l)
        rw [hr, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
        refine Submodule.sum_mem _ fun k _ => ?_
        have : ((c l : K⸨X⸩) - D l₀ * q l).coeff (-((k : ℕ) : ℤ)) • C.f k * D l =
            ((c l : K⸨X⸩) - D l₀ * q l).coeff (-((k : ℕ) : ℤ)) • submoduleInProof_82 D C.f l₀ subgroupInProof_7 subfieldInProof (Sum.inr (l, k)) := by
          simp only [submoduleInProof_82, Sum.elim_inr]
          rw [algebraMapIdentity_7, algebraMapIdentity_7]; ring
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      have hCoeffConditionIdentity_11 : CoeffCondition_18 (d + subfieldInProof) (∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l) :=
        CoeffCondition_18.mprInProof _ _ fun l _ => ((hqp l).mul (hd l)).mono (by omega)
      have hQmem : Q ∈ C.ring := C.ring.sum_mem fun l _ => C.ring.mul_mem (hq l) (hD l)
      have hCoeffConditionEqBy_7 : CoeffCondition_18 subgroupInProof_7 Q := by
        refine coeffCondition_89 hm ?_
        have : D l₀ * Q = x - ∑ l, ((c l : K⸨X⸩) - D l₀ * q l) * D l := by
          rw [hXEqDivMulCancel]; ring
        rw [this]
        exact hxp.intermediateFieldGt (hCoeffConditionIdentity_11.mono (by omega))
      rw [hXEqDivMulCancel]
      refine Submodule.add_mem _ ?_ hNsmulMemIdentity
      rw [xEqRange_2 hC hQmem hCoeffConditionEqBy_7, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Submodule.sum_mem _ fun j _ => ?_
      have : D l₀ * (Q.coeff (-((j : ℕ) : ℤ)) • C.f j) =
          Q.coeff (-((j : ℕ) : ℤ)) • submoduleInProof_82 D C.f l₀ subgroupInProof_7 subfieldInProof (Sum.inl j) := by
        simp only [submoduleInProof_82, Sum.elim_inl]
        rw [algebraMapIdentity_7, algebraMapIdentity_7]; ring
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    rw [eq_top_iff, ← (Pi.basisFun K _).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hfi := Submodule.apply_mem_span_image_of_mem_span (toFunMapAdd_24 K C.cardLeDistBound P)
      (hspanImpl (C.f i) (hSubsetAdjoinIdentity_2 _) ((coeffConditionMax hC i).mono (max_le (by have := i.1.2; omega) (by omega))))
    rw [← Set.range_comp] at hfi
    have hcoImpl : toFunMapAdd_24 K C.cardLeDistBound P (C.f i) = Pi.basisFun K _ i := by
      funext i'
      simp only [Pi.basisFun_apply, toFunMapAdd_24, LinearMap.coe_mk, AddHom.coe_mk, imLmEqReLm]
      rw [FinsumInductionImageSubsetRangeTheory.coeffIdentity_42 hC i'.2, Pi.single_apply]
      congr 1
      exact propext ⟨fun h => Subtype.ext (Fin.ext h), fun h => by rw [h]⟩
    rw [← hcoImpl]
    exact hfi

theorem idealIff_4 {R : Type} [CommRing R] {g : ℕ} {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {ι : Type}
    [Fintype ι] (D : ι → R⸨X⸩) (hD : ∀ l, D l ∈ C.ring) (l₀ : ι) {m : ℕ} (hm : CoeffCondition_2 m (D l₀)) :
    ∃ (r : ℕ) (δ : Fin r → R), ∀ (L : Type) [Field L] (ρ : R →+* L), (∃ k, ρ (δ k) ≠ 0) ↔
      Ideal.span (Set.range fun l =>
        (⟨(D l).map ρ, BaseChange.adjoinInductionMemMem ρ (hD l)⟩ : (C.map ρ).ring)) = ⊤ := by
  classical
  choose p hp using fun l => existsCoeffCondition_2 (D l)
  set d := ∑ l, p l
  have hd : ∀ l, CoeffCondition_18 d (D l) := fun l =>
    (hp l).mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
  set subfieldInProof := m + 2 * g
  set subgroupInProof_7 := d + subfieldInProof
  set P := m + subgroupInProof_7
  let M : ({i : Fin (P + 1) // (i : ℕ) ∉ C.cardLeDistBound} → Fin (subgroupInProof_7 + 1) ⊕ (ι × Fin (subfieldInProof + 1))) →
      Matrix {i : Fin (P + 1) // (i : ℕ) ∉ C.cardLeDistBound} {i : Fin (P + 1) // (i : ℕ) ∉ C.cardLeDistBound} R :=
    fun e => Matrix.of fun i j => imLmEqReLm C.cardLeDistBound P (submoduleInProof_82 D C.f l₀ subgroupInProof_7 subfieldInProof (e j)) i
  refine ⟨Fintype.card _, fun k => (M ((Fintype.equivFin _).symm k)).det, fun L _ ρ => ?_⟩
  have hLogLeL : CoeffCondition_2 m ((D l₀).map ρ) :=
    ⟨by rw [HahnSeries.map_coeff, hm.1, map_one], fun n hn => by rw [HahnSeries.map_coeff, hm.2 n hn, map_zero]⟩
  rw [← submoduleIffIdeal (BaseChange.isAdmissibleInProof_2 ρ hC) (fun l => (D l).map ρ) _ l₀ hLogLeL
    (fun l => (hd l).map ρ)]
  change (∃ k, _) ↔ Submodule.span L (Set.range fun s => imLmEqReLm C.cardLeDistBound P
    (submoduleInProof_82 (fun l => (D l).map ρ) (fun j => (C.f j).map ρ) l₀ subgroupInProof_7 subfieldInProof s)) = ⊤
  rw [matrixNeZero_67]
  have key : ∀ e, ρ (M e).det = (Matrix.of fun i j => imLmEqReLm C.cardLeDistBound P
      (submoduleInProof_82 (fun l => (D l).map ρ) (fun j => (C.f j).map ρ) l₀ subgroupInProof_7 subfieldInProof (e j)) i).det := by
    intro e
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M, imLmEqReLm]
    rw [← HahnSeries.map_coeff, submoduleIdentity_225]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, (key _) ▸ hk⟩
  · rintro ⟨e, he⟩
    refine ⟨Fintype.equivFin _ e, ?_⟩
    show ρ (M ((Fintype.equivFin _).symm (Fintype.equivFin _ e))).det ≠ 0
    rw [Equiv.symm_apply_apply, key]
    exact he

end Arithmetic.MilnorWood.GenusImpl.FinsuppWeightTheory
