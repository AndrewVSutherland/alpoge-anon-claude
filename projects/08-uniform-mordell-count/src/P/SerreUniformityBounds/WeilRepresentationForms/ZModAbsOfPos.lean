import P.SerreUniformityBounds.WeilRepresentationForms.CorollariesCondition
import P.SerreUniformityBounds.WeilRepresentationForms.IccBound

open Finset Real

namespace Corollaries

open DvdOfDvdMulRightOfGcdOneIocFilterTheory
private lemma quadraticMapIdentity_2 {R : Type*} [CommRing R] (Q : QuadraticForm R (Fin 2 → R)) (x y : R) :
    Q ![x, y] = Q ![1, 0] * x ^ 2 + QuadraticMap.polar Q ![1, 0] ![0, 1] * x * y +
      Q ![0, 1] * y ^ 2 := by
  have hvImpl : (![x, y] : Fin 2 → R) = x • ![1, 0] + y • ![0, 1] := by
    ext i; fin_cases i <;> simp
  have hp : Q (x • ![1, 0] + y • ![0, 1]) = QuadraticMap.polar Q (x • ![1, 0]) (y • ![0, 1]) +
      Q (x • ![1, 0]) + Q (y • ![0, 1]) := by
    simp only [QuadraticMap.polar]; ring
  rw [hvImpl, hp, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.map_smul,
    QuadraticMap.map_smul]
  simp only [smul_eq_mul]
  ring

private lemma quadraticMapDistinct {K : Type*} [Field K] (Q : QuadraticForm K (Fin 2 → K))
    (hQ : Q.Anisotropic) (h2 : (2 : K) ≠ 0) :
    Q ![1, 0] ≠ 0 ∧ Q ![0, 1] ≠ 0 ∧
      4 * Q ![1, 0] * Q ![0, 1] - QuadraticMap.polar Q ![1, 0] ![0, 1] ^ 2 ≠ 0 := by
  have h10Impl : Q ![1, 0] ≠ 0 := fun h => by
    have := congrFun (hQ _ h) 0; simp at this
  refine ⟨h10Impl, fun h => by have := congrFun (hQ _ h) 1; simp at this, fun h => ?_⟩
  set β := QuadraticMap.polar Q ![1, 0] ![0, 1]
  have hz : Q ![β, -2 * Q ![1, 0]] = 0 := by
    rw [quadraticMapIdentity_2]; linear_combination (Q ![1, 0]) * h
  have := congrFun (hQ _ hz) 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, neg_mul, neg_eq_zero,
    mul_eq_zero] at this
  tauto

private def icc_14 (a b : ℕ) : Finset (ℤ × ℤ) := Icc (-(a : ℤ)) a ×ˢ Icc (-(b : ℤ)) b

private lemma iccIff_2 {a b : ℕ} {z : ℤ × ℤ} :
    z ∈ icc_14 a b ↔ (-(a : ℤ) ≤ z.1 ∧ z.1 ≤ a) ∧ (-(b : ℤ) ≤ z.2 ∧ z.2 ≤ b) := by
  simp [icc_14, mem_product, mem_Icc]

private lemma iccEqAdd_3 (a b : ℕ) : (icc_14 a b).card = (2 * a + 1) * (2 * b + 1) := by
  simp only [icc_14, card_product, Int.card_Icc]
  rw [show ((a : ℤ) + 1 - -(a : ℤ)).toNat = 2 * a + 1 by omega,
    show ((b : ℤ) + 1 - -(b : ℤ)).toNat = 2 * b + 1 by omega]

private def zMod_247 (p : ℕ) (α β γ : ZMod p) (s t : ℤ × ℤ) : ZMod p :=
  2 * α * s.1 * t.1 + β * (s.1 * t.2 + s.2 * t.1) + 2 * γ * s.2 * t.2

private lemma zModNeZero_17 {p : ℕ} {n : ℤ} (hn : n ≠ 0) (h : |n| < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact fun hd => hn (Int.eq_zero_of_abs_lt_dvd hd h)

private lemma aEqB_48 {p : ℕ} {m n : ℤ} (h : |m - n| < p) (he : (m : ZMod p) = n) : m = n := by
  by_contra hNeInProof
  exact zModNeZero_17 (sub_ne_zero.2 hNeInProof) h (by push_cast; rw [he, sub_self])

private lemma zModCastZeroEq {p : ℕ} [Fact p.Prime] {α β γ : ZMod p} {b : ℕ} (hγ : 2 * γ ≠ 0)
    (hp : 2 * b < p) {s t t' : ℤ × ℤ} (hs : s.1 = 0) (hs2Impl : s.2 ≠ 0) (hsbImpl : |s.2| < p)
    (ht : -(b : ℤ) ≤ t.2 ∧ t.2 ≤ b) (ht' : -(b : ℤ) ≤ t'.2 ∧ t'.2 ≤ b) (h1 : t.1 = t'.1)
    (hP : zMod_247 p α β γ s t = 0) (hP' : zMod_247 p α β γ s t' = 0) : t.2 = t'.2 := by
  have hc := zModNeZero_17 (p := p) hs2Impl hsbImpl
  simp only [zMod_247, hs, Int.cast_zero, h1] at hP hP'
  have e : (s.2 : ZMod p) * (2 * γ * (t.2 - t'.2)) = 0 := by linear_combination hP - hP'
  rcases mul_eq_zero.1 e with h | h
  · exact absurd h hc
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h hγ
  refine aEqB_48 ?_ (sub_eq_zero.1 h)
  have : (2 * b : ℤ) < p := by exact_mod_cast hp
  rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]

private lemma zModIdentity_313 {p : ℕ} (α β γ : ZMod p) (s t : ℤ × ℤ) :
    zMod_247 p α β γ s t = zMod_247 p α β γ t s := by
  simp only [zMod_247]; ring

private lemma filterLeCard {p : ℕ} [Fact p.Prime] (α β γ : ZMod p) (a b : ℕ) (hγ : 2 * γ ≠ 0)
    (hdisc : 4 * α * γ - β ^ 2 ≠ 0) (hab : a ≤ b) (hp : 2 * b < p) :
    ((icc_14 a b ×ˢ icc_14 a b).filter fun z => zMod_247 p α β γ z.1 z.2 = 0).card ≤
      4 * (icc_14 a b).card + ((((icc_14 a b).filter fun s => s.1 ≠ 0) ×ˢ
        ((icc_14 a b).filter fun s => s.1 ≠ 0)).filter fun z =>
          ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card := by
  set submoduleInProof_39 := icc_14 a b
  set X := (submoduleInProof_39 ×ˢ submoduleInProof_39).filter fun z => zMod_247 p α β γ z.1 z.2 = 0
  have hpb : (2 * b : ℤ) < p := by exact_mod_cast hp
  have hab' : (a : ℤ) ≤ b := by exact_mod_cast hab
  have normBoundInProof_36 : ∀ z ∈ submoduleInProof_39, |z.1| < p := fun z hz => by
    rw [iccIff_2] at hz; rw [abs_lt]; constructor <;> linarith [hz.1.1, hz.1.2]
  have normBoundInProof_5 : ∀ z ∈ submoduleInProof_39, |z.2| < p := fun z hz => by
    rw [iccIff_2] at hz; rw [abs_lt]; constructor <;> linarith [hz.2.1, hz.2.2]
  have hByIdentity_34 : ∀ z, z ∈ X ↔ (z.1 ∈ submoduleInProof_39 ∧ z.2 ∈ submoduleInProof_39) ∧ zMod_247 p α β γ z.1 z.2 = 0 := fun z => by
    simp only [X, mem_filter, mem_product]
  set xNeZeroIsHomogeneousXNotMem := X.filter fun z => z.1 = 0
  set injectiveNeSubmatrix := X.filter fun z => z.2 = 0
  set logLeSubmodule := X.filter fun z => z.1 ≠ 0 ∧ z.1.1 = 0
  set finitePlaceLeHeight := X.filter fun z => z.2 ≠ 0 ∧ z.2.1 = 0
  set aLeCard := X.filter fun z => z.1.1 ≠ 0 ∧ z.2.1 ≠ 0
  have hcover : X ⊆ xNeZeroIsHomogeneousXNotMem ∪ injectiveNeSubmatrix ∪ logLeSubmodule ∪ finitePlaceLeHeight ∪ aLeCard := by
    intro z hz
    simp only [xNeZeroIsHomogeneousXNotMem, injectiveNeSubmatrix, logLeSubmodule, finitePlaceLeHeight, aLeCard, mem_union, mem_filter]
    by_cases h0 : z.1 = 0
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hz, h0⟩)))
    by_cases h1 : z.2 = 0
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hz, h1⟩)))
    by_cases h2 : z.1.1 = 0
    · exact Or.inl (Or.inl (Or.inr ⟨hz, h0, h2⟩))
    by_cases h3 : z.2.1 = 0
    · exact Or.inl (Or.inr ⟨hz, h1, h3⟩)
    exact Or.inr ⟨hz, h2, h3⟩
  have c0 : xNeZeroIsHomogeneousXNotMem.card ≤ submoduleInProof_39.card := by
    refine card_le_card_of_injOn (fun z => z.2) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := mem_filter.1 (mem_coe.1 hz); exact mem_coe.2 ((hByIdentity_34 z).1 hz.1).1.2
    · have hz := mem_filter.1 (mem_coe.1 hz); have hz' := mem_filter.1 (mem_coe.1 hz')
      exact Prod.ext (hz.2.trans hz'.2.symm) h
  have c1 : injectiveNeSubmatrix.card ≤ submoduleInProof_39.card := by
    refine card_le_card_of_injOn (fun z => z.1) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := mem_filter.1 (mem_coe.1 hz); exact mem_coe.2 ((hByIdentity_34 z).1 hz.1).1.1
    · have hz := mem_filter.1 (mem_coe.1 hz); have hz' := mem_filter.1 (mem_coe.1 hz')
      exact Prod.ext h (hz.2.trans hz'.2.symm)
  have c2 : logLeSubmodule.card ≤ submoduleInProof_39.card := by
    refine card_le_card_of_injOn (fun z => (z.2.1, z.1.2)) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := (hByIdentity_34 z).1 (mem_filter.1 (mem_coe.1 hz)).1
      have h1 := iccIff_2.1 hz.1.1
      have h2 := iccIff_2.1 hz.1.2
      exact mem_coe.2 (iccIff_2.2 ⟨⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩,
        ⟨h1.2.1, h1.2.2⟩⟩)
    · have hz := mem_filter.1 (mem_coe.1 hz)
      have hz' := mem_filter.1 (mem_coe.1 hz')
      have maxNonnegative_9 := (hByIdentity_34 z).1 hz.1
      have hHzIdentity_6 := (hByIdentity_34 z').1 hz'.1
      simp only [Prod.mk.injEq] at h
      have hs : z.1 = z'.1 := Prod.ext (hz.2.2.trans hz'.2.2.symm) h.2
      have hs2Impl : z.1.2 ≠ 0 := fun h0 => hz.2.1 (Prod.ext hz.2.2 h0)
      have ht := zModCastZeroEq hγ hp hz.2.2 hs2Impl (normBoundInProof_5 _ maxNonnegative_9.1.1)
        (iccIff_2.1 maxNonnegative_9.1.2).2 (iccIff_2.1 hHzIdentity_6.1.2).2 h.1 maxNonnegative_9.2 (hs ▸ hHzIdentity_6.2)
      exact Prod.ext hs (Prod.ext h.1 ht)
  have c3Impl : finitePlaceLeHeight.card ≤ submoduleInProof_39.card := by
    refine card_le_card_of_injOn (fun z => (z.1.1, z.2.2)) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := (hByIdentity_34 z).1 (mem_filter.1 (mem_coe.1 hz)).1
      have h1 := iccIff_2.1 hz.1.1
      have h2 := iccIff_2.1 hz.1.2
      exact mem_coe.2 (iccIff_2.2 ⟨h1.1, h2.2⟩)
    · have hz := mem_filter.1 (mem_coe.1 hz)
      have hz' := mem_filter.1 (mem_coe.1 hz')
      have maxNonnegative_9 := (hByIdentity_34 z).1 hz.1
      have hHzIdentity_6 := (hByIdentity_34 z').1 hz'.1
      simp only [Prod.mk.injEq] at h
      have ht : z.2 = z'.2 := Prod.ext (hz.2.2.trans hz'.2.2.symm) h.2
      have ht2Impl : z.2.2 ≠ 0 := fun h0 => hz.2.1 (Prod.ext hz.2.2 h0)
      have hP := maxNonnegative_9.2
      have hP' := hHzIdentity_6.2
      rw [zModIdentity_313] at hP hP'
      have hs := zModCastZeroEq hγ hp hz.2.2 ht2Impl (normBoundInProof_5 _ maxNonnegative_9.1.2)
        (iccIff_2.1 maxNonnegative_9.1.1).2 (iccIff_2.1 hHzIdentity_6.1.1).2 h.1 hP (ht ▸ hP')
      exact Prod.ext (Prod.ext h.1 hs) ht
  have ofNatCond : aLeCard.card ≤ ((((icc_14 a b).filter fun s => s.1 ≠ 0) ×ˢ
      ((icc_14 a b).filter fun s => s.1 ≠ 0)).filter fun z =>
        ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card := by
    set S := submoduleInProof_39.filter fun s => s.1 ≠ 0
    let first : ℤ × ℤ → ZMod p := fun t => 2 * α * t.1 + β * t.2
    let second : ℤ × ℤ → ZMod p := fun t => β * t.1 + 2 * γ * t.2
    set T := submoduleInProof_39.filter fun t => t.1 ≠ 0 ∧ second t ≠ 0
    let slope : ℤ × ℤ → ZMod p := fun s => (s.2 : ZMod p) / s.1
    let matrixInProof_78 : ℤ × ℤ → ZMod p := fun t => -first t / second t
    have hS : ∀ s ∈ S, (s.1 : ZMod p) ≠ 0 := fun s hs => by
      have hs := mem_filter.1 hs; exact zModNeZero_17 hs.2 (normBoundInProof_36 _ hs.1)
    have hsub : aLeCard ⊆ (S ×ˢ T).filter fun z => slope z.1 = matrixInProof_78 z.2 := by
      intro z hz
      have hz := mem_filter.1 hz
      have maxNonnegative_9 := (hByIdentity_34 z).1 hz.1
      have hs1 : (z.1.1 : ZMod p) ≠ 0 := zModNeZero_17 hz.2.1 (normBoundInProof_36 _ maxNonnegative_9.1.1)
      have ht1Impl : (z.2.1 : ZMod p) ≠ 0 := zModNeZero_17 hz.2.2 (normBoundInProof_36 _ maxNonnegative_9.1.2)
      have hP : first z.2 * z.1.1 + second z.2 * z.1.2 = 0 := by
        have := maxNonnegative_9.2; simp only [zMod_247] at this; simp only [first, second]
        linear_combination this
      have hsecImpl : second z.2 ≠ 0 := by
        intro h0
        rw [h0, zero_mul, add_zero] at hP
        have hf : first z.2 = 0 := (mul_eq_zero.1 hP).resolve_right hs1
        have : (4 * α * γ - β ^ 2) * z.2.1 = 0 := by
          simp only [first, second] at hf h0; linear_combination 2 * γ * hf - β * h0
        exact (mul_eq_zero.1 this).elim hdisc ht1Impl
      simp only [mem_filter, mem_product, S, T]
      refine ⟨⟨⟨maxNonnegative_9.1.1, hz.2.1⟩, maxNonnegative_9.1.2, hz.2.2, hsecImpl⟩, ?_⟩
      simp only [slope, matrixInProof_78]
      rw [div_eq_div_iff hs1 hsecImpl]
      linear_combination hP
    have hT : ((T ×ˢ T).filter fun z => matrixInProof_78 z.1 = matrixInProof_78 z.2) ⊆
        (S ×ˢ S).filter fun z => slope z.1 = slope z.2 := by
      intro z hz
      simp only [mem_filter, mem_product, S, T] at hz ⊢
      obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5, h6Impl⟩, h⟩ := hz
      refine ⟨⟨⟨h1, h2⟩, h4, h5⟩, ?_⟩
      have hCardEqGcongr := zModNeZero_17 (p := p) h2 (normBoundInProof_36 _ h1)
      have hAddEqBy := zModNeZero_17 (p := p) h5 (normBoundInProof_36 _ h4)
      simp only [matrixInProof_78, slope] at h ⊢
      rw [div_eq_div_iff h3 h6Impl] at h
      rw [div_eq_div_iff hCardEqGcongr hAddEqBy]
      have : (4 * α * γ - β ^ 2) * ((z.1.2 : ZMod p) * z.2.1 - z.2.2 * z.1.1) = 0 := by
        simp only [first, second] at h; linear_combination h
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdisc)
    have hD : ((S ×ˢ S).filter fun z => slope z.1 = slope z.2) =
        (S ×ˢ S).filter fun z => ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1 := by
      refine filter_congr fun z hz => ?_
      have hz := mem_product.1 hz
      simp only [slope]
      exact div_eq_div_iff (hS _ hz.1) (hS _ hz.2)
    have key := filterBound_11 S T slope matrixInProof_78
    have hc1 := card_le_card hsub
    have hc2Impl := card_le_card hT
    rw [hD] at key hc2Impl
    omega
  calc X.card ≤ (xNeZeroIsHomogeneousXNotMem ∪ injectiveNeSubmatrix ∪ logLeSubmodule ∪ finitePlaceLeHeight ∪ aLeCard).card := card_le_card hcover
    _ ≤ xNeZeroIsHomogeneousXNotMem.card + injectiveNeSubmatrix.card + logLeSubmodule.card + finitePlaceLeHeight.card + aLeCard.card := by
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
        exact card_union_le _ _
    _ ≤ 4 * submoduleInProof_39.card + aLeCard.card := by omega
    _ ≤ _ := Nat.add_le_add_left ofNatCond _
private lemma iccBound_22 {p : ℕ} [Fact p.Prime] (a b : ℕ) :
    (((((icc_14 a b).filter fun s => s.1 ≠ 0) ×ˢ ((icc_14 a b).filter fun s => s.1 ≠ 0)).filter
      fun z => ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card : ℝ) ≤
      (2 * (((2 * a * b : ℕ) : ℤ) / p : ℤ) + 1) *
        (2 * b * (4 * (a * (∑ d ∈ Icc 1 a, (1 / (d : ℝ))) ^ 2)) + (2 * a + 1) ^ 2) := by
  set K : ℤ := ((2 * a * b : ℕ) : ℤ) / p
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hK : 0 ≤ K := Int.ediv_nonneg (by positivity) hp0.le
  set XaImpl := (Icc (-(a : ℤ)) a).filter (· ≠ 0)
  set submoduleHb := Icc (-(b : ℤ)) b
  set T := (((XaImpl ×ˢ XaImpl) ×ˢ Icc (-K) K) ×ˢ (submoduleHb ×ˢ submoduleHb)).filter
    fun q : ((ℤ × ℤ) × ℤ) × (ℤ × ℤ) => q.1.1.1 * q.2.2 - q.1.1.2 * q.2.1 = q.1.2 * (p : ℤ)
  have h1 : ((((icc_14 a b).filter fun s => s.1 ≠ 0) ×ˢ ((icc_14 a b).filter fun s => s.1 ≠ 0)).filter
      fun z => ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card ≤ T.card := by
    refine card_le_card_of_injOn (fun z => (((z.1.1, z.2.1), (z.1.1 * z.2.2 - z.2.1 * z.1.2) / p),
      (z.1.2, z.2.2))) (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · have hz := mem_filter.1 (mem_coe.1 hz)
      obtain ⟨⟨hs, hs1⟩, ht, ht1Impl⟩ := And.intro (mem_filter.1 (mem_product.1 hz.1).1)
        (mem_filter.1 (mem_product.1 hz.1).2)
      rw [iccIff_2] at hs ht
      have hdvd : (p : ℤ) ∣ z.1.1 * z.2.2 - z.2.1 * z.1.2 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; linear_combination -hz.2
      have hk := Int.ediv_mul_cancel hdvd
      set k := (z.1.1 * z.2.2 - z.2.1 * z.1.2) / p
      have hxv : |z.1.1 * z.2.2| ≤ a * b := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 hs.1) (abs_le.2 ht.2) (abs_nonneg _) (by positivity)
      have hyuImpl : |z.2.1 * z.1.2| ≤ a * b := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ht.1) (abs_le.2 hs.2) (abs_nonneg _) (by positivity)
      have hMixedEmbeddingEqBy := abs_le.1 hxv
      have hAbsLeIdentity_3 := abs_le.1 hyuImpl
      have hPowEqHb : (((2 * a * b : ℕ) : ℤ)) = 2 * a * b := by push_cast; ring
      have hk1Impl : k ≤ K := Int.le_ediv_of_mul_le hp0 (by rw [hk, hPowEqHb]; linarith)
      have hk2Impl : -k ≤ K := Int.le_ediv_of_mul_le hp0 (by rw [neg_mul, hk, hPowEqHb]; linarith)
      refine mem_coe.2 (mem_filter.2 ⟨?_, ?_⟩)
      · simp only [mem_product, mem_filter, mem_Icc, XaImpl, submoduleHb]
        exact ⟨⟨⟨⟨hs.1, hs1⟩, ht.1, ht1Impl⟩, by linarith, hk1Impl⟩, hs.2, ht.2⟩
      · simp only
        rw [hk]
    · simp only [Prod.mk.injEq] at h
      obtain ⟨⟨⟨h1, h2⟩, -⟩, h3, h4⟩ := h
      exact Prod.ext (Prod.ext h1 h3) (Prod.ext h2 h4)
  have h2 : T.card = ∑ q ∈ (XaImpl ×ˢ XaImpl) ×ˢ Icc (-K) K,
      ((submoduleHb ×ˢ submoduleHb).filter fun w => q.1.1 * w.2 - q.1.2 * w.1 = q.2 * (p : ℤ)).card :=
    filterIdentity_12 _ _ (fun (q : (ℤ × ℤ) × ℤ) (w : ℤ × ℤ) => q.1.1 * w.2 - q.1.2 * w.1 = q.2 * (p : ℤ))
  have hb : (0 : ℤ) ≤ b := by positivity
  have h3 : (T.card : ℝ) ≤ ∑ q ∈ (XaImpl ×ˢ XaImpl) ×ˢ Icc (-K) K,
      (2 * (b : ℤ) * Int.gcd q.1.1 q.1.2 / |((q.1.1 : ℤ) : ℝ)| + 1 : ℝ) := by
    rw [h2, Nat.cast_sum]
    refine sum_le_sum fun q hq => ?_
    have hx : q.1.1 ≠ 0 := (mem_filter.1 (mem_product.1 (mem_product.1 hq).1).1).2
    have := iccLeGcd q.1.1 q.1.2 (q.2 * (p : ℤ)) b hx hb
    push_cast at this ⊢
    exact this
  have hIdealIdentity_19 : (((Icc (-K) K).card : ℕ) : ℝ) = 2 * K + 1 := by
    rw [Int.card_Icc]
    have : (((K + 1 - -K).toNat : ℕ) : ℤ) = 2 * K + 1 := by omega
    exact_mod_cast this
  have hOneStrictBound_4 : ((XaImpl.card : ℕ) : ℝ) ≤ 2 * a + 1 := by
    have : XaImpl.card ≤ (Icc (-(a : ℤ)) a).card := card_filter_le _ _
    rw [Int.card_Icc] at this
    have h' : XaImpl.card ≤ 2 * a + 1 := by omega
    exact_mod_cast h'
  have hsum : ∑ x ∈ XaImpl, ∑ y ∈ XaImpl, (Int.gcd x y : ℝ) / |(x : ℝ)| ≤
      4 * (a * (∑ d ∈ Icc 1 a, (1 / (d : ℝ))) ^ 2) := iccBound_14 a
  rw [sum_product, sum_product] at h3
  simp only [sum_const, hIdealIdentity_19, nsmul_eq_mul] at h3
  simp only [← mul_sum] at h3
  push_cast at h3
  have h4 : ∑ x ∈ XaImpl, ∑ y ∈ XaImpl, (2 * (b : ℝ) * Int.gcd x y / |(x : ℝ)| + 1) ≤
      2 * b * (4 * (a * (∑ d ∈ Icc 1 a, (1 / (d : ℝ))) ^ 2)) + (2 * a + 1) ^ 2 := by
    have e : ∑ x ∈ XaImpl, ∑ y ∈ XaImpl, (2 * (b : ℝ) * Int.gcd x y / |(x : ℝ)| + 1) =
        2 * b * ∑ x ∈ XaImpl, ∑ y ∈ XaImpl, (Int.gcd x y : ℝ) / |(x : ℝ)| + (XaImpl.card : ℝ) * XaImpl.card := by
      rw [mul_sum]
      simp only [mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
      congr 1
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      ring
    rw [e]
    have hCardIdentity_110 : (0 : ℝ) ≤ XaImpl.card := by positivity
    have : (XaImpl.card : ℝ) * XaImpl.card ≤ (2 * a + 1) ^ 2 := by nlinarith
    have hb' : (0 : ℝ) ≤ 2 * b := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsum hb']
  have hK' : (0 : ℝ) ≤ 2 * K + 1 := by
    have : (0 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  calc _ ≤ (T.card : ℝ) := by exact_mod_cast h1
    _ ≤ _ := h3
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hK'

private lemma iccBound_23 {p : ℕ} [Fact p.Prime] (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (A B : ℕ) :
    ((icc_14 A B ×ˢ icc_14 A B).filter fun z =>
        Q ![(z.1.1 : ZMod p), z.1.2] = Q ![(z.2.1 : ZMod p), z.2.2]).card ≤
      ((icc_14 (2 * A) (2 * B) ×ˢ icc_14 (2 * A) (2 * B)).filter fun z =>
        zMod_247 p (Q ![1, 0]) (QuadraticMap.polar Q ![1, 0] ![0, 1]) (Q ![0, 1]) z.1 z.2 = 0).card := by
  refine card_le_card_of_injOn
    (fun z => ((z.1.1 - z.2.1, z.1.2 - z.2.2), (z.1.1 + z.2.1, z.1.2 + z.2.2)))
    (fun z hz => ?_) (fun z hz z' hz' h => ?_)
  · obtain ⟨hm, hq⟩ := mem_filter.1 (mem_coe.1 hz)
    obtain ⟨hu, hvImpl⟩ := mem_product.1 hm
    rw [iccIff_2] at hu hvImpl
    refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨iccIff_2.2 ?_, iccIff_2.2 ?_⟩, ?_⟩)
    · push_cast; omega
    · push_cast; omega
    · rw [quadraticMapIdentity_2 Q (z.1.1 : ZMod p) (z.1.2 : ZMod p),
        quadraticMapIdentity_2 Q (z.2.1 : ZMod p) (z.2.2 : ZMod p)] at hq
      simp only [zMod_247]
      push_cast
      linear_combination 2 * hq
  · simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    exact Prod.ext (Prod.ext (by omega) (by omega)) (Prod.ext (by omega) (by omega))

theorem zModAbsOfPos : PrimeQuadraticFormCondition := by
  intro p _ Q A B s hQ hA1 hAB hp
  have hp2 : (2 : ZMod p) ≠ 0 := by
    have := zModNeZero_17 (p := p) (n := 2) (by norm_num)
      (by rw [abs_of_pos (by norm_num)]; exact_mod_cast (by omega : 2 < p))
    exact_mod_cast this
  obtain ⟨-, hγ, hdisc⟩ := quadraticMapDistinct Q hQ hp2
  set α := Q ![1, 0]
  set β := QuadraticMap.polar Q ![1, 0] ![0, 1]
  set γ := Q ![0, 1]
  set f : ℤ × ℤ → ZMod p := fun w => Q ![(w.1 : ZMod p), (w.2 : ZMod p)]
  have hs : ((s : ℤ) : ZMod p) ≠ 0 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have hE : ((icc_14 A B ×ˢ icc_14 A B).filter fun z => f z.1 = ((s : ℤ) : ZMod p) * f z.2).card ≤
      ((icc_14 A B ×ˢ icc_14 A B).filter fun z => f z.1 = f z.2).card := by
    have key := filterBound_11 (icc_14 A B) (icc_14 A B) f (fun w => ((s : ℤ) : ZMod p) * f w)
    have hG : ((icc_14 A B ×ˢ icc_14 A B).filter fun z =>
        ((s : ℤ) : ZMod p) * f z.1 = ((s : ℤ) : ZMod p) * f z.2) =
        (icc_14 A B ×ˢ icc_14 A B).filter fun z => f z.1 = f z.2 :=
      filter_congr fun z _ => mul_right_inj' hs
    rw [hG] at key
    omega
  have hO := filterLeCard α β γ (2 * A) (2 * B) (mul_ne_zero hp2 hγ) hdisc (by omega) (by omega)
  have hC := iccBound_22 (p := p) (2 * A) (2 * B)
  have hV := iccBound_23 Q A B
  set D := ((((icc_14 (2 * A) (2 * B)).filter fun s => s.1 ≠ 0) ×ˢ
    ((icc_14 (2 * A) (2 * B)).filter fun s => s.1 ≠ 0)).filter fun z =>
      ((z.1.2 : ℤ) : ZMod p) * z.2.1 = z.2.2 * z.1.1).card
  set K : ℤ := (((2 * (2 * A) * (2 * B) : ℕ) : ℤ) / p)
  set H := ∑ d ∈ Icc 1 (2 * A), (1 / (d : ℝ))
  have prodMulDistribHprod : ((icc_14 (2 * A) (2 * B)).card : ℝ) = (4 * A + 1) * (4 * B + 1) := by
    rw [iccEqAdd_3]; push_cast; ring
  have hQuadraticMap : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have hQuadraticMap_2 : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hLogLeAdd_3 : 0 ≤ log (A : ℝ) := log_nonneg hQuadraticMap
  set L := 1 + log (A : ℝ)
  have hL : 1 ≤ L := by linarith
  have hH0 : 0 ≤ H := sum_nonneg fun _ _ => by positivity
  have hH : H ≤ 2 * L := by
    have h1 := iccLeLog_8 (2 * A)
    have h2 : log ((2 * A : ℕ) : ℝ) = log 2 + log A := by
      push_cast; exact log_mul (by norm_num) (by positivity)
    have h3 := log_two_lt_d9
    rw [h2] at h1
    simp only [L]
    linarith
  have hK0 : (0 : ℝ) ≤ K := by
    have : (0 : ℤ) ≤ K := Int.ediv_nonneg (by positivity) (by positivity)
    exact_mod_cast this
  have hK : (K : ℝ) ≤ 8 * (A * B / p) := by
    have h1 : K * (p : ℤ) ≤ ((2 * (2 * A) * (2 * B) : ℕ) : ℤ) := Int.ediv_mul_le _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have h2 : (K : ℝ) * p ≤ 8 * A * B := by
      have : ((K * (p : ℤ) : ℤ) : ℝ) ≤ (((2 * (2 * A) * (2 * B) : ℕ) : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at this
      linarith
    rw [mul_div_assoc', le_div_iff₀ hp0]
    linarith
  set Y := (A : ℝ) * B / p
  have hY : 0 ≤ Y := by positivity
  set M := (A : ℝ) * B
  have hM : 1 ≤ M := by nlinarith
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hCardEqHY : (4 * A + 1) * (4 * B + 1) ≤ 25 * M := by nlinarith
  have hsq : (2 * ((2 * A : ℕ) : ℝ) + 1) ^ 2 ≤ 25 * M := by push_cast; nlinarith
  have hH2 : H ^ 2 ≤ 4 * L ^ 2 := by nlinarith
  have hOneBound_31 : 2 * ((2 * B : ℕ) : ℝ) * (4 * ((2 * A : ℕ) * H ^ 2)) + (2 * ((2 * A : ℕ) : ℝ) + 1) ^ 2 ≤
      153 * M * L ^ 2 := by
    push_cast at hsq ⊢
    nlinarith
  have hOneBound_24 : 2 * (K : ℝ) + 1 ≤ 16 * (1 + Y) := by linarith
  have hD : (D : ℝ) ≤ 16 * (1 + Y) * (153 * M * L ^ 2) := by
    refine hC.trans (mul_le_mul hOneBound_24 hOneBound_31 (by positivity) (by positivity))
  have hchain : ((icc_14 A B ×ˢ icc_14 A B).filter fun z => f z.1 = ((s : ℤ) : ZMod p) * f z.2).card ≤
      4 * (icc_14 (2 * A) (2 * B)).card + D := hE.trans (hV.trans hO)
  have hRealEqTrue : (((icc_14 A B ×ˢ icc_14 A B).filter fun z =>
      f z.1 = ((s : ℤ) : ZMod p) * f z.2).card : ℝ) ≤ 4 * ((4 * A + 1) * (4 * B + 1)) + D := by
    rw [← prodMulDistribHprod]; exact_mod_cast hchain
  have hfin : 4 * ((4 * A + 1) * (4 * B + 1)) + (D : ℝ) ≤ 10 ^ 5 * (1 + Y) * M * L ^ 2 := by
    have : 0 ≤ Y * M * L ^ 2 := by positivity
    nlinarith
  exact hRealEqTrue.trans hfin

end Corollaries
