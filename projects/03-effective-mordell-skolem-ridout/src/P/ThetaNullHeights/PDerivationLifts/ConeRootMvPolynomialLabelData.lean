module
public import P.ThetaNullHeights.PDerivationLifts.ConeCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight

open MvPolynomial PDerivationLifts

namespace ConeCondition_6

structure ConeRootMvPolynomialLabelData {𝒞 : Cone} {g : ℕ} (𝓗 : ConeFintypeDecEqLabelData 𝒞 g) {k : Type} [Field k]
    (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (p b : ℕ) (ω : k) (P : 𝓗.LabelConstMvPolynomialData k) : Prop where
  weight : ∀ l f e, (P.const l f e).IsWeightedHomogeneous 𝒞.expBound (p * (𝒞.k₁ + 1) + b) ∧
    ∀ c, (P.lin l f e c).IsWeightedHomogeneous 𝒞.expBound (p * 𝒞.k₁ + b)
  bGt : ∀ (S : Type) [CommRing S] [Algebra k S] (x : 𝒞.θ ⊕ 𝒞.η → S), 𝓗.AevalIsUnitCondition x →
    aeval x root = algebraMap k S ω → P.EulerAevalLinLabelData p x
  rank : ∀ x : 𝒞.θ ⊕ 𝒞.η → k, 𝓗.AevalIsUnitCondition x → aeval x root = ω → ∀ f E₀,
    aeval x (𝒞.W f * 𝓗.D E₀) ≠ 0 → ∀ ξ, LinearIndependent k fun j l => P.valueImpl x ξ l f (E₀ j)

private theorem depEqZero_13 (p : ℕ) {K : Type} [CommRing K] (a : K) : depInProof_6 p a 0 = 0 :=
  Finset.sum_eq_zero fun i hi => by
    rw [zero_pow (Nat.sub_pos_of_lt (Finset.mem_Ioo.1 hi).2).ne', mul_zero, zero_mul]

section Part

variable {𝒞 : Cone} {k : Type} [Field k] {J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)}
  {𝒮 : UltrafilterTendstoTendstoCharZero k} {𝒜 : GenIndexLocRedData 𝒮} (π : 𝒞.ConeIdealMvPolynomialToBaseData J 𝒜)

private theorem aevalEqZero_145 {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
    (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (hJImpl : ∀ G ∈ J, aeval z G = 0) :
    ∀ G ∈ RingHom.ker π.mvPolynomialRed, aeval z G = 0 := fun G hG => by
  rw [π.hRingHomEqCastRingHom] at hG
  refine (sup_le ?_ ?_ : 𝒞.I.map (map (Int.castRingHom k)) ⊔ J ≤ RingHom.ker (aeval z)) hG
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, RingHom.mem_ker, ← algebraMap_int_eq, aeval_map_algebraMap]
    exact hz G hG
  · exact fun G hG => RingHom.mem_ker.mpr (hJImpl G hG)

private def sizeBound {A : Type} [CommRing A] [Algebra k A] (z : 𝒞.θ ⊕ 𝒞.η → A)
    (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (hJImpl : ∀ G ∈ J, aeval z G = 0) : 𝒮.Red →ₐ[k] A :=
  (Ideal.Quotient.liftₐ (RingHom.ker π.mvPolynomialRed) (aeval z) (aevalEqZero_145 π hz hJImpl)).comp
    (Ideal.quotientKerAlgEquivOfSurjective π.surjectiveInProof_6).symm.toAlgHom

variable {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
  (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (hJImpl : ∀ G ∈ J, aeval z G = 0)

private theorem sizeBoundEqAeval (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :
    sizeBound π z hz hJImpl (π.mvPolynomialRed G) = aeval z G := by
  have h : (Ideal.quotientKerAlgEquivOfSurjective π.surjectiveInProof_6).symm (π.mvPolynomialRed G) =
      Ideal.Quotient.mk _ G := (AlgEquiv.symm_apply_eq _).mpr rfl
  show Ideal.Quotient.liftₐ (RingHom.ker π.mvPolynomialRed) (aeval z) (aevalEqZero_145 π hz hJImpl)
    ((Ideal.quotientKerAlgEquivOfSurjective π.surjectiveInProof_6).symm (π.mvPolynomialRed G)) = _
  rw [h]
  rfl

private theorem sizeBoundEqAeval_2 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    sizeBound π z hz hJImpl (𝒮.red (π.toBase G)) = aeval z G := by
  rw [π.hRedEqCastRingHom, sizeBoundEqAeval, ← algebraMap_int_eq, aeval_map_algebraMap]

include hz hJImpl in
private theorem aevalEqZero_207 {φ : 𝒞.Φ} (hφ : φ ∉ Set.range π.index) : aeval z (𝒞.W φ) = 0 := by
  have h := congrArg (sizeBound π z hz hJImpl) (π.hCastRingHomEqZero φ hφ)
  rwa [sizeBoundEqAeval, map_zero, ← algebraMap_int_eq, aeval_map_algebraMap] at h

private def mvPolynomialInProof_934 (w : 𝒮.Base) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ :=
  Function.surjInv π.surjectiveIdealSpan w

private theorem toBaseEqW (w : 𝒮.Base) : π.toBase (mvPolynomialInProof_934 π w) = w :=
  Function.surjInv_eq _ _

private theorem subMembership_43 {G G' : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ}
    (h : π.toBase G = π.toBase G') : G - G' ∈ 𝒞.I := by
  rw [← π.hRingHomIdentity, RingHom.mem_ker, map_sub, h, sub_self]

include hz in
private theorem subMembershipMapAddEq {p : ℕ} {δ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → A} (hδ : AevalMvPolynomialCondition p 𝒞.I z δ)
    {G G' : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} (h : π.toBase G = π.toBase G') : δ G = δ G' := by
  have hH := subMembership_43 π h
  have h1 := hδ.1.map_add G' (G - G')
  rw [show G' + (G - G') = G by ring, hδ.2 _ hH] at h1
  have h0 : aeval z (G - G') = 0 := hz _ hH
  rw [h1]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h0, depEqZero_13, mul_zero, add_zero,
    sub_zero]

private theorem sizeBoundGtMvPolynomial {p : ℕ} {δ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → A} (hδ : AevalMvPolynomialCondition p 𝒞.I z δ) :
    MapAddDepMapMulLeftEqAddData p ((sizeBound π z hz hJImpl : 𝒮.Red →+* A).comp 𝒮.red) 1 fun w => δ (mvPolynomialInProof_934 π w) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · obtain ⟨G, rfl⟩ := π.surjectiveIdealSpan a
    obtain ⟨H, rfl⟩ := π.surjectiveIdealSpan b
    simp only [RingHom.comp_apply, RingHom.coe_coe, sizeBoundEqAeval_2]
    rw [subMembershipMapAddEq π hz hδ (G := mvPolynomialInProof_934 π _) (G' := G + H)
        (by rw [toBaseEqW, map_add]),
      subMembershipMapAddEq π hz hδ (toBaseEqW π _), subMembershipMapAddEq π hz hδ (toBaseEqW π _),
      hδ.1.map_add]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  · obtain ⟨G, rfl⟩ := π.surjectiveIdealSpan a
    obtain ⟨H, rfl⟩ := π.surjectiveIdealSpan b
    simp only [RingHom.comp_apply, RingHom.coe_coe, sizeBoundEqAeval_2]
    rw [subMembershipMapAddEq π hz hδ (G := mvPolynomialInProof_934 π _) (G' := G * H)
        (by rw [toBaseEqW, map_mul]),
      subMembershipMapAddEq π hz hδ (toBaseEqW π _), subMembershipMapAddEq π hz hδ (toBaseEqW π _),
      hδ.1.map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

private def filterInProof_3 (z v : 𝒞.θ ⊕ 𝒞.η → A) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : A :=
  ∑ l, v l * aeval z (pderiv l G)

private theorem filterIdentity_15 (v : 𝒞.θ ⊕ 𝒞.η → A) (G H : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    filterInProof_3 z v (G - H) = filterInProof_3 z v G - filterInProof_3 z v H := by
  simp only [filterInProof_3, map_sub, mul_sub, Finset.sum_sub_distrib]

private theorem filterIdentity_33 (v : 𝒞.θ ⊕ 𝒞.η → A) (G H : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    filterInProof_3 z v (G + H) = filterInProof_3 z v G + filterInProof_3 z v H := by
  simp only [filterInProof_3, map_add, mul_add, Finset.sum_add_distrib]

private theorem filterEqAeval (v : 𝒞.θ ⊕ 𝒞.η → A) (G H : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    filterInProof_3 z v (G * H) = aeval z G * filterInProof_3 z v H + aeval z H * filterInProof_3 z v G := by
  simp only [filterInProof_3, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun l _ => by ring

private theorem filterIdentity_6 (v : 𝒞.θ ⊕ 𝒞.η → A) (c : 𝒞.θ ⊕ 𝒞.η) : filterInProof_3 z v (X c) = v c := by
  simp [filterInProof_3, pderiv_X, Pi.single_apply]

private def tangentImpl (v : 𝒞.θ ⊕ 𝒞.η → A) (hvImpl : ConeFintypeDecEqLabelData.EqnCondition 𝒞 z v) : 𝒮.Base →+ A :=
  AddMonoidHom.mk' (fun w => filterInProof_3 z v (mvPolynomialInProof_934 π w)) fun a b => by
    have key : ∀ {G G'}, π.toBase G = π.toBase G' → filterInProof_3 z v G = filterInProof_3 z v G' := fun h =>
      sub_eq_zero.mp (by rw [← filterIdentity_15]; exact hvImpl _ (subMembership_43 π h))
    rw [← filterIdentity_33]
    exact key (by rw [toBaseEqW, map_add, toBaseEqW, toBaseEqW])

private theorem tangentEqFilter (v : 𝒞.θ ⊕ 𝒞.η → A) (hvImpl : ConeFintypeDecEqLabelData.EqnCondition 𝒞 z v)
    (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : tangentImpl π v hvImpl (π.toBase G) = filterInProof_3 z v G :=
  sub_eq_zero.mp (by
    rw [show tangentImpl π v hvImpl (π.toBase G) = filterInProof_3 z v (mvPolynomialInProof_934 π (π.toBase G)) from rfl,
      ← filterIdentity_15]
    exact hvImpl _ (subMembership_43 π (toBaseEqW π _)))

end Part

private theorem aevalEqZero_28 {𝒞 : Cone} {k : Type} [Field k]
    {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} {A : Type} [CommRing A] [Algebra k A]
    {z : 𝒞.θ ⊕ 𝒞.η → A} {ω : k} (h : aeval z root = algebraMap k A ω) :
    ∀ G ∈ 𝒞.idealMvPolynomial_16 root ω, aeval z G = 0 := by
  refine fun G hG => (Ideal.span_le.mpr ?_ : 𝒞.idealMvPolynomial_16 root ω ≤ RingHom.ker (aeval z)) hG
  rw [Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_C,
    ← algebraMap_int_eq, aeval_map_algebraMap, h, sub_self]

section Lift

variable {𝒞 : Cone} {k : Type} [Field k] {J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)}
  {𝒮 : UltrafilterTendstoTendstoCharZero k} {𝒜 : GenIndexLocRedData 𝒮} (π : 𝒞.ConeIdealMvPolynomialToBaseData J 𝒜)

open Classical in
private def mvPolynomialInProof_666 (d : ℕ) (c : 𝒮.Red) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k :=
  if hc : c ∈ 𝒮.grade d then (π.isHomogeneousIffClosure d c hc).choose else 0

private theorem mvPolynomialIsWeightedHomogeneous_6 (d : ℕ) (c : 𝒮.Red) :
    (mvPolynomialInProof_666 π d c).IsWeightedHomogeneous 𝒞.expBound d := by
  unfold mvPolynomialInProof_666
  split_ifs with hc
  · exact (π.isHomogeneousIffClosure d c hc).choose_spec.1
  · exact isWeightedHomogeneous_zero _ _ _

private theorem mvPolynomialEqC {d : ℕ} {c : 𝒮.Red} (hc : c ∈ 𝒮.grade d) :
    π.mvPolynomialRed (mvPolynomialInProof_666 π d c) = c := by
  unfold mvPolynomialInProof_666
  rw [dif_pos hc]
  exact (π.isHomogeneousIffClosure d c hc).choose_spec.2

variable {g : ℕ} {𝓗 : ConeFintypeDecEqLabelData 𝒞 g} {ℒ : Type} {d₀ d₁ : ℕ} {P₀ : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Red}
  {P : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Coord → 𝒮.Red}

variable (𝓗 d₀ d₁ P₀ P) in
open Classical in
private def labelConst : 𝓗.LabelConstMvPolynomialData k where
  Label := ℒ
  const l φ e := if hφ : ∃ f, π.index f = φ then mvPolynomialInProof_666 π d₀ (P₀ l hφ.choose e) else 0
  lin l φ e c := if hφ : ∃ f, π.index f = φ then
    ∑ i ∈ Finset.univ.filter (fun i => π.rootIff_2 hφ.choose i = c), mvPolynomialInProof_666 π d₁ (P l hφ.choose e i)
    else 0

private theorem labelConstEqMvPolynomial (l : (labelConst π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame) (e : 𝓗.E) :
    (labelConst π 𝓗 d₀ d₁ P₀ P).const l (π.index f) e = mvPolynomialInProof_666 π d₀ (P₀ l f e) := by
  have h : ∃ f', π.index f' = π.index f := ⟨f, rfl⟩
  have hc : h.choose = f := π.index.injective h.choose_spec
  simp only [labelConst, dif_pos h, hc]

private theorem labelConstEqUniv (l : (labelConst π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame) (e : 𝓗.E)
    (c : 𝒞.θ) :
    (labelConst π 𝓗 d₀ d₁ P₀ P).lin l (π.index f) e c =
      ∑ i ∈ Finset.univ.filter (fun i => π.rootIff_2 f i = c), mvPolynomialInProof_666 π d₁ (P l f e i) := by
  have h : ∃ f', π.index f' = π.index f := ⟨f, rfl⟩
  have hc : h.choose = f := π.index.injective h.choose_spec
  simp only [labelConst, dif_pos h, hc]

private theorem labelConstEqZero_2 {φ : 𝒞.Φ} (hφ : ¬∃ f, π.index f = φ)
    (l : (labelConst π 𝓗 d₀ d₁ P₀ P).Label) (e : 𝓗.E) :
    (labelConst π 𝓗 d₀ d₁ P₀ P).const l φ e = 0 := by
  simp only [labelConst, dif_neg hφ]

private theorem labelConstEqZero {φ : 𝒞.Φ} (hφ : ¬∃ f, π.index f = φ)
    (l : (labelConst π 𝓗 d₀ d₁ P₀ P).Label) (e : 𝓗.E) (c : 𝒞.θ) :
    (labelConst π 𝓗 d₀ d₁ P₀ P).lin l φ e c = 0 := by
  simp only [labelConst, dif_neg hφ]

private theorem labelConstEqZero_3 {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
    {φ : 𝒞.Φ} (hφ : ¬∃ f, π.index f = φ) (ξ : 𝒞.θ → A) (l : (labelConst π 𝓗 d₀ d₁ P₀ P).Label)
    (e : 𝓗.E) :
    (labelConst π 𝓗 d₀ d₁ P₀ P).valueImpl z ξ l φ e = 0 := by
  simp [ConeFintypeDecEqLabelData.LabelConstMvPolynomialData.valueImpl, labelConstEqZero_2 π hφ, labelConstEqZero π hφ]

variable {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
  (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (hJImpl : ∀ G ∈ J, aeval z G = 0)
  (hP₀ : ∀ l f e, P₀ l f e ∈ 𝒮.grade d₀) (hP : ∀ l f e i, P l f e i ∈ 𝒮.grade d₁)

include hP in
private theorem aevalEqSum_3 (l : (labelConst π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame) (e : 𝓗.E)
    (F : 𝒞.θ → A) :
    ∑ c, aeval z ((labelConst π 𝓗 d₀ d₁ P₀ P).lin l (π.index f) e c) * F c =
      ∑ i, sizeBound π z hz hJImpl (P l f e i) * F (π.rootIff_2 f i) := by
  simp only [labelConstEqUniv, map_sum, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ (π.rootIff_2 f)
    fun i => sizeBound π z hz hJImpl (P l f e i) * F (π.rootIff_2 f i)]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2, ← sizeBoundEqAeval π hz hJImpl, mvPolynomialEqC π (hP l f e i)]

include hP₀ hP in
private theorem labelConstEqSizeBound (ξ : 𝒞.θ → A) (l : (labelConst π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame)
    (e : 𝓗.E) :
    (labelConst π 𝓗 d₀ d₁ P₀ P).valueImpl z ξ l (π.index f) e =
      sizeBound π z hz hJImpl (P₀ l f e) + ∑ i, sizeBound π z hz hJImpl (P l f e i) * ξ (π.rootIff_2 f i) := by
  simp only [ConeFintypeDecEqLabelData.LabelConstMvPolynomialData.valueImpl]
  rw [aevalEqSum_3 π hz hJImpl hP, labelConstEqMvPolynomial, ← sizeBoundEqAeval π hz hJImpl,
    mvPolynomialEqC π (hP₀ l f e)]

end Lift

theorem existsRoot {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] {𝒞 : Cone}
    {𝒮 : UltrafilterTendstoTendstoCharZero k} {𝒜 : GenIndexLocRedData 𝒮} {g : ℕ} (𝓗 : ConeFintypeDecEqLabelData 𝒞 g) {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ}
    {ω : k} {b : ℕ} (π : 𝒞.ConeIdealMvPolynomialToBaseData (𝒞.idealMvPolynomial_16 root ω) 𝒜) (h : g = 𝒮.dim) {ℒ : Type}
    (P₀ : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Red) (P : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Coord → 𝒮.Red)
    (hΔ : ∀ α, ∃ n : ℕ, ¬p ∣ n ∧ 𝒞.Δ α = n • 𝓗.U α) (hk : 𝒮.naturalInProof_7 = 𝒞.k₁)
    (hcol : LawsCondition 𝒜 (𝓗.encodeBound h π.toBase) p b P₀ P) :
    ∃ P' : 𝓗.LabelConstMvPolynomialData k, ConeRootMvPolynomialLabelData 𝓗 root p b ω P' := by
  subst h
  obtain ⟨hW, hC, hX, hF, hR⟩ := hcol
  have hP₀ : ∀ l f e, P₀ l f e ∈ 𝒮.grade (p * (𝒞.k₁ + 1) + b) := fun l f e => by
    rw [← hk]; exact (hW l f e).1
  have hP : ∀ l f e i, P l f e i ∈ 𝒮.grade (p * 𝒞.k₁ + b) := fun l f e i => by
    rw [← hk]; exact (hW l f e).2.1 i
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hn : ∀ α, ∃ n : ℕ, (n : k) ≠ 0 ∧ 𝒞.Δ α = n • 𝓗.U α := fun α => by
    obtain ⟨n, hn, h⟩ := hΔ α
    exact ⟨n, (CharP.cast_eq_zero_iff k p n).not.mpr hn, h⟩
  refine ⟨labelConst π 𝓗 (p * (𝒞.k₁ + 1) + b) (p * 𝒞.k₁ + b) P₀ P, fun l φ e => ?_,
    fun S _ _ x hx oneLeExpExp => ?_, fun x hx oneLeExpExp φ E₀ hNeInProof ξ => ?_⟩
  · by_cases hφ : ∃ f, π.index f = φ
    · obtain ⟨f, rfl⟩ := hφ
      refine ⟨?_, fun c => ?_⟩
      · rw [labelConstEqMvPolynomial]; exact mvPolynomialIsWeightedHomogeneous_6 π _ _
      · rw [labelConstEqUniv]
        exact IsWeightedHomogeneous.sum _ _ _ fun i _ => mvPolynomialIsWeightedHomogeneous_6 π _ _
    · refine ⟨?_, fun c => ?_⟩
      · rw [labelConstEqZero_2 π hφ]; exact isWeightedHomogeneous_zero _ _ _
      · rw [labelConstEqZero π hφ]; exact isWeightedHomogeneous_zero _ _ _
  · have hJx := aevalEqZero_28 oneLeExpExp
    have hred := sizeBoundEqAeval_2 π hx.1 hJx
    have hcov : 𝒜.ElimCondition_2 (sizeBound π x hx.1 hJx : 𝒮.Red →+* S) := by
      obtain ⟨α, hα⟩ := hx.2
      obtain ⟨n, hn, hAevalDistinct_24⟩ := hn α
      refine π.covers S _ α ?_
      show IsUnit (sizeBound π x hx.1 hJx (𝒮.red _))
      rw [hred, hAevalDistinct_24, map_nsmul, nsmul_eq_mul, ← map_natCast (algebraMap k S)]
      exact ((Ne.isUnit hn).map _).mul hα
    have hjacImpl : ∀ f, aeval x (𝒞.W (π.index f)) = sizeBound π x hx.1 hJx (𝒮.red (𝒮.jacobian f)) :=
      fun f => by rw [π.mulEqDerivative, hred]
    refine ⟨fun l φ e => ?_, fun δ hδ l φ φ' e => ?_, fun ξ l φ e E₀ => ?_,
      fun v hvImpl a φ E₀ hu zzImpl hzzImpl l => ?_⟩
    · by_cases hφ : ∃ f, π.index f = φ
      · obtain ⟨f, rfl⟩ := hφ
        rw [aevalEqSum_3 π hx.1 hJx hP l f e (fun c => x (.inl c) ^ p)]
        have := congrArg (sizeBound π x hx.1 hJx) (hW l f e).2.2
        simpa only [map_sum, map_mul, map_pow, map_zero, π.frame_eq, hred, aeval_X] using this
      · simp [labelConstEqZero π hφ]
    · have hLe_2 : ∀ G, δ (mvPolynomialInProof_934 π (π.toBase G)) = δ G := fun G =>
        subMembershipMapAddEq π hx.1 hδ (toBaseEqW π _)
      by_cases hφ' : ∃ f', π.index f' = φ'
      · obtain ⟨f', rfl⟩ := hφ'
        by_cases hφ : ∃ f, π.index f = φ
        · obtain ⟨f, rfl⟩ := hφ
          have PtsBijOnCondition := hX S _ _ hcov (sizeBoundGtMvPolynomial π hx.1 hJx hδ) l f f' e
          simp only [RingHom.coe_coe, π.frame_eq, hLe_2] at PtsBijOnCondition
          rw [labelConstEqSizeBound π hx.1 hJx hP₀ hP, labelConstEqSizeBound π hx.1 hJx hP₀ hP, hjacImpl, hjacImpl]
          exact PtsBijOnCondition
        · rw [labelConstEqZero_3 π hφ, aevalEqZero_207 π hx.1 hJx hφ, zero_pow hp0, zero_mul, mul_zero]
      · rw [labelConstEqZero_3 π hφ', aevalEqZero_207 π hx.1 hJx hφ', zero_pow hp0, zero_mul, mul_zero]
    · by_cases hφ : ∃ f, π.index f = φ
      · obtain ⟨f, rfl⟩ := hφ
        have h1 : aeval x (𝓗.D E₀) ^ p * sizeBound π x hx.1 hJx (P₀ l f e) =
            ∑ j, 𝓗.isOfFinOrderEqValuationIdentity x E₀ e j ^ p * sizeBound π x hx.1 hJx (P₀ l f (E₀ j)) := by
          have := congrArg (sizeBound π x hx.1 hJx) (hC l f e E₀).1
          simpa only [map_mul, map_pow, map_sum, ConeFintypeDecEqLabelData.encodeBound, Fin.cast_refl, Function.comp_id,
            hred, ConeFintypeDecEqLabelData.isOfFinOrderEqValuationIdentity] using this
        have h2 : ∀ i, aeval x (𝓗.D E₀) ^ p * sizeBound π x hx.1 hJx (P l f e i) =
            ∑ j, 𝓗.isOfFinOrderEqValuationIdentity x E₀ e j ^ p * sizeBound π x hx.1 hJx (P l f (E₀ j) i) := fun i => by
          have := congrArg (sizeBound π x hx.1 hJx) ((hC l f e E₀).2 i)
          simpa only [map_mul, map_pow, map_sum, ConeFintypeDecEqLabelData.encodeBound, Fin.cast_refl, Function.comp_id,
            hred, ConeFintypeDecEqLabelData.isOfFinOrderEqValuationIdentity] using this
        simp only [labelConstEqSizeBound π hx.1 hJx hP₀ hP, mul_add, Finset.sum_add_distrib]
        rw [h1]
        congr 1
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [← mul_assoc]
        rw [← Finset.sum_mul, h2 i]
      · simp [labelConstEqZero_3 π hφ]
    · by_cases hφ : ∃ f, π.index f = φ
      · obtain ⟨f, rfl⟩ := hφ
        have hmul : ∀ a b, tangentImpl π v hvImpl (a * b) =
            (sizeBound π x hx.1 hJx : 𝒮.Red →+* S) (𝒮.red a) * tangentImpl π v hvImpl b +
              (sizeBound π x hx.1 hJx : 𝒮.Red →+* S) (𝒮.red b) * tangentImpl π v hvImpl a := by
          intro a b
          obtain ⟨G, rfl⟩ := π.surjectiveIdealSpan a
          obtain ⟨H, rfl⟩ := π.surjectiveIdealSpan b
          rw [← map_mul π.toBase G H, tangentEqFilter, tangentEqFilter, tangentEqFilter, filterEqAeval]
          show _ = sizeBound π x hx.1 hJx _ * _ + sizeBound π x hx.1 hJx _ * _
          rw [hred, hred]
        have hunit : IsUnit ((sizeBound π x hx.1 hJx : 𝒮.Red →+* S) (𝒮.red
            ((𝓗.encodeBound rfl π.toBase).t a * 𝒮.jacobian f * (𝓗.encodeBound rfl π.toBase).D E₀))) := by
          simpa only [RingHom.coe_coe, map_mul, ConeFintypeDecEqLabelData.encodeBound, Fin.cast_refl, Function.comp_id,
            π.mulEqDerivative, hred, aeval_X, mul_assoc] using hu
        have HF := hF S _ (tangentImpl π v hvImpl) hcov hmul a f E₀ hunit zzImpl (fun e' => by
          simpa only [RingHom.coe_coe, ConeFintypeDecEqLabelData.encodeBound, hred, tangentEqFilter, filterIdentity_6,
            ConeFintypeDecEqLabelData.conjIdentity] using hzzImpl e') l
        simp only [π.frame_eq, tangentEqFilter, filterIdentity_6, mul_assoc, ← Finset.mul_sum,
          RingHom.coe_coe] at HF
        simp only [mul_assoc, ← Finset.mul_sum]
        refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) HF
        rw [aevalEqSum_3 π hx.1 hJx hP l f e (fun c => v (.inl c) ^ p)]
      · simp [labelConstEqZero π hφ]
  · have hJx := aevalEqZero_28 (oneLeExpExp.trans (Algebra.algebraMap_self_apply ω).symm)
    have hred := sizeBoundEqAeval_2 π hx.1 hJx
    by_cases hφ : ∃ f, π.index f = φ
    · obtain ⟨f, rfl⟩ := hφ
      obtain ⟨α, hα⟩ := hx.2
      obtain ⟨n, hn, hAevalDistinct_24⟩ := hn α
      have hreg := (π.regular (sizeBound π x hx.1 hJx) α (by
        rw [hred, hAevalDistinct_24, map_nsmul, nsmul_eq_mul]; exact mul_ne_zero hn hα.ne_zero)).1
      have RelativeInequalityAtEquivCondition := hR k _ f E₀ (ξ ∘ π.rootIff_2 f) hreg (by
        simpa only [RingHom.coe_coe, map_mul, π.mulEqDerivative, hred, ConeFintypeDecEqLabelData.encodeBound, Fin.cast_refl,
          Function.comp_id] using hNeInProof)
      simp only [labelConstEqSizeBound π hx.1 hJx hP₀ hP]
      simp only [RingHom.coe_coe, Function.comp_apply] at RelativeInequalityAtEquivCondition
      exact RelativeInequalityAtEquivCondition
    · exact (hNeInProof (by rw [map_mul, aevalEqZero_207 π hx.1 hJx hφ, zero_mul])).elim

end ConeCondition_6

end Arithmetic.AbelianHeights.ThetaNullHeight
