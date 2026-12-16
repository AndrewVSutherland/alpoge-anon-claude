import P.PointedCurveHeights.MarkedCurveCells.TableLinear
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

noncomputable section

open MvPolynomial Arithmetic.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable
open GenusImpl

variable {g n N : ℕ} {co : Fin N → CardCarrier n}

private def equivOfInjective (hcoImpl : Function.Injective co) (q : CardCarrier n) (hq : q ∈ Set.range co) : Fin N :=
  (Equiv.ofInjective co hcoImpl).symm ⟨q, hq⟩

private theorem qIdentity_35 (hcoImpl : Function.Injective co) (q : CardCarrier n) (hq : q ∈ Set.range co) :
    co (equivOfInjective hcoImpl q hq) = q :=
  Equiv.apply_ofInjective_symm hcoImpl ⟨q, hq⟩

private def genusRangeIcc (g : ℕ) (k : Fin (GenusImpl.rangeIccInProof g).card) : ℕ × ℤ := ((GenusImpl.rangeIccInProof g).equivFin.symm k).1

private theorem injectiveInProof_174 (g : ℕ) : Function.Injective (genusRangeIcc g) :=
  Subtype.val_injective.comp (GenusImpl.rangeIccInProof g).equivFin.symm.injective

private theorem rangeEqGenus_2 (g : ℕ) : Set.range (genusRangeIcc g) = GenusImpl.rangeIccInProof g := by
  ext q
  refine ⟨fun ⟨k, hk⟩ => hk ▸ ((GenusImpl.rangeIccInProof g).equivFin.symm k).2, fun hq => ⟨(GenusImpl.rangeIccInProof g).equivFin ⟨q, hq⟩, ?_⟩⟩
  simp [genusRangeIcc]

private theorem inlMemRange_2 (hrange : Set.range co = rangeIccInProof g n) (k : Fin (GenusImpl.rangeIccInProof g).card) :
    Sum.inl (genusRangeIcc g k) ∈ Set.range co := by
  rw [hrange, rangeIccInProof, Finset.mem_coe, Finset.inl_mem_disjSum, ← Finset.mem_coe, ← rangeEqGenus_2]
  exact ⟨k, rfl⟩

private def hrangeInProof (hcoImpl : Function.Injective co) (hrange : Set.range co = rangeIccInProof g n)
    (k : Fin (GenusImpl.rangeIccInProof g).card) : Fin N :=
  equivOfInjective hcoImpl _ (inlMemRange_2 hrange k)

private def isEquivEqExp {A : Type} [CommRing A] (hcoImpl : Function.Injective co) (z : Fin N → A) (i : Fin n) (j : ℕ) : A :=
  if j = 0 then 1 else if h : (Sum.inr (i, j) : CardCarrier n) ∈ Set.range co then z (equivOfInjective hcoImpl _ h) else 0

private def mvPolynomialInProof_758 {τ : Type} (hcoImpl : Function.Injective co) (v : Fin N → τ) (i : Fin n) (j : ℕ) :
    MvPolynomial τ ℤ :=
  if j = 0 then 1 else if h : (Sum.inr (i, j) : CardCarrier n) ∈ Set.range co then X (v (equivOfInjective hcoImpl _ h)) else 0

private theorem aevalIdentity_720 {τ A : Type} [CommRing A] (hcoImpl : Function.Injective co) (v : Fin N → τ) (x : τ → A)
    (i : Fin n) (j : ℕ) : aeval x (mvPolynomialInProof_758 hcoImpl v i j) = isEquivEqExp hcoImpl (x ∘ v) i j := by
  unfold mvPolynomialInProof_758 isEquivEqExp
  split_ifs <;> simp

private abbrev EqnsCarrier (g N : ℕ) : Type := Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)

private def genusRangeIcc_2 (hcoImpl : Function.Injective co) (hrange : Set.range co = rangeIccInProof g n) :
    Fin (GenusImpl.rangeIccInProof g).card ⊕ Fin (GenusImpl.rangeIccInProof g).card ⊕ Fin (2 * g + 3) → EqnsCarrier g N :=
  Sum.map (hrangeInProof hcoImpl hrange) (Sum.map (hrangeInProof hcoImpl hrange) id)

private def genusRangeIcc_3 (hcoImpl : Function.Injective co) (hrange : Set.range co = rangeIccInProof g n) :
    Fin (GenusImpl.rangeIccInProof g).card ⊕ Fin (2 * g) → EqnsCarrier g N :=
  Sum.elim (fun k => Sum.inl (hrangeInProof hcoImpl hrange k)) fun h => Sum.inr (Sum.inr (Fin.castAdd 3 h))

private def mvPolynomialInProof_845 (hcoImpl : Function.Injective co) (hrange : Set.range co = rangeIccInProof g n) (e : ℕ)
    (T : ℕ → ℕ → MvPolynomial (Fin (GenusImpl.rangeIccInProof g).card ⊕ Fin (2 * g)) ℤ) (i : Fin n) (l : ℕ) :
    MvPolynomial (EqnsCarrier g N) ℤ :=
  C ((small g ^ e : ℕ) : ℤ) * mvPolynomialInProof_758 hcoImpl Sum.inl i l -
    ∑ j ∈ Finset.range (4 * g + 2), rename (genusRangeIcc_3 hcoImpl hrange) (T l j) * mvPolynomialInProof_758 hcoImpl (Sum.inr ∘ Sum.inl) i j

private def eqns (hcoImpl : Function.Injective co) (hrange : Set.range co = rangeIccInProof g n) (S : Finset ℕ)
    (P₁ : Fin (powLeAck_2 g) → MvPolynomial (Fin (GenusImpl.rangeIccInProof g).card ⊕ Fin (GenusImpl.rangeIccInProof g).card ⊕ Fin (2 * g + 3)) ℤ)
    (e : ℕ) (T : ℕ → ℕ → MvPolynomial (Fin (GenusImpl.rangeIccInProof g).card ⊕ Fin (2 * g)) ℤ) :
    Fin (powLeAck_2 g) ⊕ (Fin n × Fin (4 * g + 2)) ⊕ (Fin n × Fin (4 * g + 2)) → MvPolynomial (EqnsCarrier g N) ℤ :=
  Sum.elim (fun i => rename (genusRangeIcc_2 hcoImpl hrange) (P₁ i)) (Sum.elim (fun a => mvPolynomialInProof_845 hcoImpl hrange e T a.1 a.2)
    fun a => if (a.2 : ℕ) ∈ S then mvPolynomialInProof_758 hcoImpl (Sum.inr ∘ Sum.inl) a.1 a.2 else 0)

private theorem boundedDegree {σ : Type} {s t : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded s p) (hst : s ≤ t) :
    Bounded t p :=
  (boundedDegree_2 σ σ s t p p).1 hst h

private theorem xStrictBound_6 (x : ℕ) : x < ex x := by
  unfold ex
  calc x < x + 2 := by omega
    _ = (x + 2) ^ 1 := (pow_one _).symm
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem powBoundInProof_1119 (x : ℕ) : (x + 2) ^ 2 ≤ ex x :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem monotoneGenus : Monotone ex := fun a b h => by
  unfold ex
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem xLePow_43 (k x : ℕ) : x ≤ ex^[k] x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (xStrictBound_6 _).le

private theorem powBoundInProof_644 {k k' x x' : ℕ} (hk : k ≤ k') (hx : x ≤ x') : ex^[k] x ≤ ex^[k'] x' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Function.iterate_add_apply]
  exact monotoneGenus.iterate k (hx.trans (xLePow_43 d x'))

private theorem monotoneInProof_70 : Monotone powLeAck_2 := fun a b h => by
  unfold powLeAck_2
  exact powBoundInProof_644 (powBoundInProof_644 le_rfl h) h

private theorem addBound_524 (g n : ℕ) :
    powLeAck_2 g + n * (4 * g + 2) + n * (4 * g + 2) ≤ arithmeticGeneratorsCondition g n ∧ powLeAck_2 g + (4 * g + 4) ≤ arithmeticGeneratorsCondition g n := by
  set H := powLeAck_2 (g + n)
  have h₁ : powLeAck_2 g ≤ H := monotoneInProof_70 (by omega)
  have h₂ : g + n ≤ H := xLePow_43 _ _
  have h₃ : (H + 2) ^ 2 ≤ ex H := powBoundInProof_1119 H
  have h₄ : (ex H + 2) ^ 2 ≤ ex (ex H) := powBoundInProof_1119 _
  have h₅ : ex (ex H) ≤ arithmeticGeneratorsCondition g n := by
    show ex (ex H) ≤ ex (ex (ex H))
    exact (xStrictBound_6 _).le
  have h₆ : (H + 2) ^ 4 ≤ ex (ex H) := by
    calc (H + 2) ^ 4 = ((H + 2) ^ 2) ^ 2 := by ring
      _ ≤ (ex H + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ ex (ex H) := h₄
  have hg : g ≤ H := by omega
  have hn : n ≤ H := by omega
  have h₇ : n * (4 * g + 2) ≤ H * (4 * H + 2) := Nat.mul_le_mul hn (by omega)
  constructor
  · nlinarith
  · nlinarith

private theorem boundedDegreeMvPolynomial_3 {σ : Type} (s : ℕ) : Bounded s (0 : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ s s 0 0).2.1

private theorem boundedDegreeMvPolynomial {σ : Type} (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 1 1 0 0).2.2.1 i

private theorem boundedDegreeMvPolynomial_4 {σ : Type} (s : ℕ) (m : ℤ) (hm : m.natAbs ≤ 2 ^ s) : Bounded s (C m : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ s s 0 0).2.2.2.1 m hm

private theorem boundedDegree_5 {σ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded s P) : Bounded s (-P) :=
  (boundedDegree_2 σ σ s s P P).2.2.2.2.1 h

private theorem boundedDegree_6 {σ : Type} {s : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded s P) (hQ : Bounded s Q) :
    Bounded (s + 1) (P + Q) :=
  (boundedDegree_2 σ σ s s P Q).2.2.2.2.2.1 hP hQ

private theorem boundedDegree_3 {σ : Type} {s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded s P) (hQ : Bounded t Q) :
    Bounded (s + t) (P * Q) :=
  (boundedDegree_2 σ σ s t P Q).2.2.2.2.2.2.1 hP hQ

private theorem boundedDegreeRename {σ τ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded s P) (f : σ → τ) :
    Bounded s (rename f P) :=
  (boundedDegree_2 σ τ s s P P).2.2.2.2.2.2.2.2.2.1 h f

private theorem boundedDegreeMembership_2 {σ τ : Type} {s : ℕ} (t : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (h : ∀ i ∈ t, Bounded s (f i)) : Bounded (s + t.card) (∑ i ∈ t, f i) :=
  ((boundedDegree_2 σ τ s s 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 t f h).1

private theorem boundedDegreeMvPolynomial_76 {τ : Type} (hcoImpl : Function.Injective co) (v : Fin N → τ) (i : Fin n) (j : ℕ) :
    Bounded 1 (mvPolynomialInProof_758 hcoImpl v i j) := by
  unfold mvPolynomialInProof_758
  split_ifs
  · simpa using boundedDegreeMvPolynomial_4 (σ := τ) 1 1 (by norm_num)
  · exact boundedDegreeMvPolynomial _
  · exact boundedDegreeMvPolynomial_3 1

private theorem aevalIff_38 {ι σ : Type} [Fintype ι] {m B : ℕ} (hm : Fintype.card ι ≤ m)
    (Q : ι → MvPolynomial σ ℤ) (hQ : ∀ a, Bounded B (Q a)) :
    ∃ P : Fin m → MvPolynomial σ ℤ, (∀ k, Bounded B (P k)) ∧
      ∀ {A : Type} [CommRing A] (x : σ → A), (∀ k, aeval x (P k) = 0) ↔ ∀ a, aeval x (Q a) = 0 := by
  classical
  obtain ⟨f⟩ : Nonempty (ι ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using hm)
  refine ⟨Function.extend f Q 0, fun k => ?_, fun x => ⟨fun h a => ?_, fun h k => ?_⟩⟩
  · by_cases hk : ∃ a, f a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [f.injective.extend_apply]
      exact hQ a
    · rw [Function.extend_apply' _ _ _ hk]
      exact boundedDegreeMvPolynomial_3 B
  · have := h (f a)
    rwa [f.injective.extend_apply] at this
  · by_cases hk : ∃ a, f a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [f.injective.extend_apply]
      exact h a
    · rw [Function.extend_apply' _ _ _ hk]
      simp

private theorem boundedDegreeCard_11 (hcoImpl : Function.Injective co) (hrange : Set.range co = rangeIccInProof g n) (S : Finset ℕ)
    (P₁ : Fin (powLeAck_2 g) → MvPolynomial (Fin (GenusImpl.rangeIccInProof g).card ⊕ Fin (GenusImpl.rangeIccInProof g).card ⊕ Fin (2 * g + 3)) ℤ)
    (hP₁ : ∀ i, Bounded (powLeAck_2 g) (P₁ i)) (e : ℕ)
    (T : ℕ → ℕ → MvPolynomial (Fin (GenusImpl.rangeIccInProof g).card ⊕ Fin (2 * g)) ℤ) (he : small g ^ e ≤ 2 ^ powLeAck_2 g)
    (hT : ∀ l j, Bounded (powLeAck_2 g) (T l j)) (a) : Bounded (powLeAck_2 g + (4 * g + 4)) (eqns hcoImpl hrange S P₁ e T a) := by
  rcases a with i | a | a
  · exact boundedDegree (boundedDegreeRename (hP₁ i) _) (by omega)
  · have h₁ : Bounded (powLeAck_2 g + 1) (C ((small g ^ e : ℕ) : ℤ) * mvPolynomialInProof_758 hcoImpl (Sum.inl : Fin N → EqnsCarrier g N) a.1 a.2) :=
      boundedDegree_3 (boundedDegreeMvPolynomial_4 _ _ (by simpa using he)) (boundedDegreeMvPolynomial_76 hcoImpl _ _ _)
    have h₂ := boundedDegreeMembership_2 (Finset.range (4 * g + 2))
      (fun j => rename (genusRangeIcc_3 hcoImpl hrange) (T a.2 j) * mvPolynomialInProof_758 hcoImpl (Sum.inr ∘ Sum.inl : Fin N → EqnsCarrier g N) a.1 j)
      fun j _ => boundedDegree_3 (boundedDegreeRename (hT _ _) _) (boundedDegreeMvPolynomial_76 hcoImpl _ _ _)
    rw [Finset.card_range] at h₂
    have := boundedDegree_6 (boundedDegree h₁ (by omega : powLeAck_2 g + 1 ≤ powLeAck_2 g + 1 + (4 * g + 2))) (boundedDegree_5 h₂)
    rw [← sub_eq_add_neg] at this
    exact boundedDegree this (by omega)
  · show Bounded _ (if (a.2 : ℕ) ∈ S then _ else _)
    split_ifs
    · exact boundedDegree (boundedDegreeMvPolynomial_76 hcoImpl _ _ _) (by omega)
    · exact boundedDegreeMvPolynomial_3 _

private theorem evalIdentityIdentity_4 {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (D : CellData A g n) (q : CardCarrier n) :
    (D.map ρ).evalIdentity_2 q = ρ (D.evalIdentity_2 q) := by
  rcases q with q | q <;> simp [CellData.evalIdentity_2, CellData.map, MvPolynomialPolynomialConstBallData.map, MvPolynomialPolynomialConstBallData.c]

private theorem inrMemRange (hrange : Set.range co = rangeIccInProof g n) (i : Fin n) {j : ℕ} (hMulLeAdd : j ≠ 0)
    (hj : j < 4 * g + 2) : (Sum.inr (i, j) : CardCarrier n) ∈ Set.range co := by
  rw [hrange, rangeIccInProof, Finset.mem_coe, Finset.inr_mem_disjSum]
  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
  omega

private theorem evalIdentityIdentity_40 (hcoImpl : Function.Injective co) (hrange : Set.range co = rangeIccInProof g n) {A : Type} [CommRing A]
    (D : CellData A g n) (i : Fin n) (hD : D.val i 0 = 1) {j : ℕ} (hj : j < 4 * g + 2) :
    isEquivEqExp hcoImpl (D.evalIdentity_2 ∘ co) i j = D.val i j := by
  unfold isEquivEqExp
  split_ifs with h₀ h
  · rw [h₀, hD]
  · simp [qIdentity_35, CellData.evalIdentity_2]
  · exact absurd (inrMemRange hrange i h₀ hj) h

private theorem valueEqRepr {A : Type} [CommRing A] (p : ℕ → A) (y : A⸨X⸩) (K : ℕ)
    (hy : ∀ j, K ≤ j → y.coeff (-(j : ℤ)) = 0) :
    valueImpl p y = ∑ j ∈ Finset.range K, y.coeff (-(j : ℤ)) * p j := by
  unfold valueImpl
  refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hj (show y.coeff (-(j : ℤ)) * p j = 0 by rw [hy j (by omega), zero_mul])

private theorem coeffEqZero_88 {L R : Type} [CommRing L] [CommRing R] (ρ : L →+* R) (C : MvPolynomialPolynomialConstBallData L g)
    (hC : C.ValuationSubringMvPolynomial) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (hΦ : CoeffCondition_4 1 Φ) {l : ℕ} (hl : l < 4 * g + 2) (j : ℕ)
    (hj : 4 * g + 2 ≤ j) : (Φ ((C.map ρ).f l)).coeff (-(j : ℤ)) = 0 := by
  refine (hΦ (-(l : ℤ)) _ fun m hm => ?_).1 _ (by omega)
  have := hC l (m + l) (by omega)
  simp only [MvPolynomialPolynomialConstBallData.c, add_sub_cancel_right] at this
  simp [MvPolynomialPolynomialConstBallData.map, this]

private theorem iffAevalElim (hcoImpl : Function.Injective co) (hrange : Set.range co = rangeIccInProof g n) (S : Finset ℕ)
    (P₁ : Fin (powLeAck_2 g) → MvPolynomial (Fin (GenusImpl.rangeIccInProof g).card ⊕ Fin (GenusImpl.rangeIccInProof g).card ⊕ Fin (2 * g + 3)) ℤ)
    (e : ℕ) (T : ℕ → ℕ → MvPolynomial (Fin (GenusImpl.rangeIccInProof g).card ⊕ Fin (2 * g)) ℤ) {L R : Type} [CommRing L]
    [CommRing R] (ρ : L →+* R) (M : CellData L g n) (hM : ∀ i, M.val i 0 = 1) (z : Fin N → R) (b : Fin (2 * g) → R)
    (u : Fin 3 → R) :
    (∀ a, aeval (Sum.elim (ρ ∘ M.evalIdentity_2 ∘ co) (Sum.elim z (Fin.append b u))) (eqns hcoImpl hrange S P₁ e T a) = 0) ↔
      (∀ k, aeval (Sum.elim (ρ ∘ M.toMvPolynomialPolynomialConstBallData.imLmEqReLm (genusRangeIcc g))
        (Sum.elim (z ∘ hrangeInProof hcoImpl hrange) (Fin.append b u))) (P₁ k) = 0) ∧
      (∀ (i : Fin n) (l : Fin (4 * g + 2)), (small g : R) ^ e * ρ (M.val i l) =
        ∑ j ∈ Finset.range (4 * g + 2),
          aeval (Sum.elim (ρ ∘ M.toMvPolynomialPolynomialConstBallData.imLmEqReLm (genusRangeIcc g)) b) (T l j) * isEquivEqExp hcoImpl z i j) ∧
      (∀ (i : Fin n) (j : Fin (4 * g + 2)), (j : ℕ) ∈ S → isEquivEqExp hcoImpl z i j = 0) := by
  have h₁ : Sum.elim (ρ ∘ M.evalIdentity_2 ∘ co) (Sum.elim z (Fin.append b u)) ∘ genusRangeIcc_2 hcoImpl hrange =
      Sum.elim (ρ ∘ M.toMvPolynomialPolynomialConstBallData.imLmEqReLm (genusRangeIcc g)) (Sum.elim (z ∘ hrangeInProof hcoImpl hrange) (Fin.append b u)) := by
    funext v
    rcases v with k | k | k <;> simp [genusRangeIcc_2, hrangeInProof, qIdentity_35, CellData.evalIdentity_2, MvPolynomialPolynomialConstBallData.imLmEqReLm]
  have h₂ : Sum.elim (ρ ∘ M.evalIdentity_2 ∘ co) (Sum.elim z (Fin.append b u)) ∘ genusRangeIcc_3 hcoImpl hrange =
      Sum.elim (ρ ∘ M.toMvPolynomialPolynomialConstBallData.imLmEqReLm (genusRangeIcc g)) b := by
    funext v
    rcases v with k | k <;> simp [genusRangeIcc_3, hrangeInProof, qIdentity_35, CellData.evalIdentity_2, MvPolynomialPolynomialConstBallData.imLmEqReLm]
  have h₃ : Sum.elim (ρ ∘ M.evalIdentity_2 ∘ co) (Sum.elim z (Fin.append b u)) ∘ Sum.inl = (M.map ρ).evalIdentity_2 ∘ co := by
    funext p
    simp [evalIdentityIdentity_4]
  have h₄ : Sum.elim (ρ ∘ M.evalIdentity_2 ∘ co) (Sum.elim z (Fin.append b u)) ∘ (Sum.inr ∘ Sum.inl) = z := by
    funext p
    simp
  simp only [Sum.forall, eqns, Sum.elim_inl, Sum.elim_inr, aeval_rename, h₁, Prod.forall, mvPolynomialInProof_845, map_sub, map_mul,
    map_sum, aeval_C, aevalIdentity_720, h₂, h₃, h₄, sub_eq_zero, apply_ite (aeval _), map_zero, ite_eq_right_iff]
  refine and_congr Iff.rfl (and_congr (forall_congr' fun i => forall_congr' fun l => ?_) Iff.rfl)
  rw [evalIdentityIdentity_40 hcoImpl hrange (M.map ρ) i (by simp [CellData.map, hM]) l.2]
  simp [CellData.map]

theorem coreLinear : HeightTransferCondition_58 := by
  intro coreInProof_3 freeRingFilterCondition linear tableInProof transfer g n N S₀ co hg hCardIdentity_4 hcoImpl hrange S hS
  obtain ⟨P₁, hHrange_8, hP₁⟩ :=
    coreInProof_3.form g _ S₀ (genusRangeIcc g) hg hCardIdentity_4 (injectiveInProof_174 g) (rangeEqGenus_2 g) S hS
  obtain ⟨e, T, he, hEqInProof_35, hT⟩ := transfer g _ S₀ (genusRangeIcc g) hg hCardIdentity_4 (injectiveInProof_174 g) (rangeEqGenus_2 g)
  obtain ⟨P, hPb, hP⟩ := aevalIff_38 (m := arithmeticGeneratorsCondition g n) (B := arithmeticGeneratorsCondition g n)
    (by have := (addBound_524 g n).1; simp; omega) (eqns hcoImpl hrange S P₁ e T)
    fun a => boundedDegree (boundedDegreeCard_11 hcoImpl hrange S P₁ hHrange_8 e T he hEqInProof_35 a) (addBound_524 g n).2
  refine ⟨P, hPb, fun L R _ _ _ ρ M hM z b => ?_⟩
  have hM0Impl : ∀ i, M.val i 0 = 1 := fun i => (hM.2.2 i).1
  simp only [hP, iffAevalElim hcoImpl hrange S P₁ e T ρ M hM0Impl]
  obtain ⟨hiff, hsub⟩ := hP₁ L R ρ M.toMvPolynomialPolynomialConstBallData hM.1 (z ∘ hrangeInProof hcoImpl hrange) b
  have hunit : IsUnit ((small g : R) ^ e) := by
    have h₀ : (small g : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    simpa using ((isUnit_iff_ne_zero.mpr h₀).map ρ).pow e
  have hvalImpl : ∀ Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩, CoeffCondition_4 1 Φ →
      Φ ((M.toMvPolynomialPolynomialConstBallData.map ρ).instMulIdentityCard b) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 → ∀ (p : ℕ → R) (l : ℕ), l < 4 * g + 2 →
      ∑ j ∈ Finset.range (4 * g + 2), aeval (Sum.elim (ρ ∘ M.toMvPolynomialPolynomialConstBallData.imLmEqReLm (genusRangeIcc g)) b) (T l j) * p j =
        (small g : R) ^ e * valueImpl p (Φ ((M.toMvPolynomialPolynomialConstBallData.map ρ).f l)) := by
    intro Φ hΦ hn p l hl
    rw [valueEqRepr p _ (4 * g + 2) (coeffEqZero_88 ρ M.toMvPolynomialPolynomialConstBallData hM.1.2.1 Φ hΦ hl), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT L R ρ M.toMvPolynomialPolynomialConstBallData b Φ hM.1 hΦ hn l (by omega) j]
    ring
  refine ⟨⟨?_, ?_⟩, fun u hu u' hu' => hsub hu.1 hu'.1⟩
  · rintro ⟨D, ⟨hcs, hDv, Φ, ⟨hiso, hAevalIdentity_31⟩, hn⟩, rfl⟩
    obtain ⟨u, hu⟩ := hiff.1 ⟨D.toMvPolynomialPolynomialConstBallData, hcs, by
      funext k
      simp [hrangeInProof, qIdentity_35, CellData.evalIdentity_2, MvPolynomialPolynomialConstBallData.imLmEqReLm]⟩
    refine ⟨u, hu, fun i l => ?_, fun i j hj => ?_⟩
    · have hFactorialIdentity : D.val i 0 = 1 := (hDv.2 i).1
      rw [hvalImpl Φ hiso.1 hn _ l l.2]
      congr 1
      have h₁ := hAevalIdentity_31 i l
      simp only [CellData.map, Function.comp_apply] at h₁
      rw [h₁, valueEqRepr _ _ (4 * g + 2) (coeffEqZero_88 ρ M.toMvPolynomialPolynomialConstBallData hM.1.2.1 Φ hiso.1 l.2),
        valueEqRepr _ _ (4 * g + 2) (coeffEqZero_88 ρ M.toMvPolynomialPolynomialConstBallData hM.1.2.1 Φ hiso.1 l.2)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [evalIdentityIdentity_40 hcoImpl hrange D i hFactorialIdentity (Finset.mem_range.1 hj)]
    · rw [evalIdentityIdentity_40 hcoImpl hrange D i (hDv.2 i).1 j.2]
      refine (hDv.2 i).2.1 j ?_
      rw [show D.cardLeDistBound = S from hcs.1.2.2.1]
      exact hj
  · rintro ⟨u, hu, hV, hG⟩
    obtain ⟨D', hcs, hIdealEqTop_4⟩ := hiff.2 ⟨u, hu⟩
    have hValueEqZero_35 : D'.IsAdmissibleImpl := hcs.1.2.1
    have hOrderDistinct : D'.cardLeDistBound = S := hcs.1.2.2.1
    obtain ⟨Φ, hiso, hn⟩ := hcs.1.2.2.2
    have hmapImpl := ((tableInProof L g n M hg hM.2).2.2.2.2.2.2 R ρ).1
    have isAdmissibleInProof_14 : (M.toMvPolynomialPolynomialConstBallData.map ρ).IsAdmissibleImpl := hmapImpl.1
    have hex := fun i => ((freeRingFilterCondition R g _ isAdmissibleInProof_14).2 _ (hmapImpl.2 i)).2.2.2.2.2 D' 1 Φ hValueEqZero_35 hiso
    choose p' hp' using fun i => (hex i).1.exists
    refine ⟨⟨D', p'⟩, ⟨hcs, ⟨hValueEqZero_35, fun i => (hp' i).1⟩, Φ, ⟨hiso, fun i j => (hp' i).2 j⟩, hn⟩, ?_⟩
    funext p
    obtain ⟨q, hq⟩ : ∃ q, co p = q := ⟨_, rfl⟩
    have hmem : q ∈ rangeIccInProof g n := by rw [← hq, ← Finset.mem_coe, ← hrange]; exact ⟨p, rfl⟩
    show CellData.evalIdentity_2 _ (co p) = z p
    rw [hq]
    rcases q with q | ⟨i, j⟩
    · rw [rangeIccInProof, Finset.inl_mem_disjSum, ← Finset.mem_coe, ← rangeEqGenus_2] at hmem
      obtain ⟨k, rfl⟩ := hmem
      have hk : hrangeInProof hcoImpl hrange k = p := hcoImpl ((qIdentity_35 hcoImpl _ _).trans hq.symm)
      have h₁ := congrFun hIdealEqTop_4 k
      simp only [MvPolynomialPolynomialConstBallData.imLmEqReLm, Function.comp_apply, hk] at h₁
      simpa [CellData.evalIdentity_2] using h₁
    · rw [rangeIccInProof, Finset.inr_mem_disjSum] at hmem
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and] at hmem
      have hz : isEquivEqExp hcoImpl z i j = z p := by
        unfold isEquivEqExp
        split_ifs with h₀ h₁
        · omega
        · exact congrArg z (hcoImpl ((qIdentity_35 hcoImpl _ _).trans hq.symm))
        · exact absurd ⟨p, hq⟩ h₁
      show p' i j = z p
      rw [← hz]
      refine (linear R g D' (p' i) hg hValueEqZero_35).2 (M.toMvPolynomialPolynomialConstBallData.map ρ) 1 Φ (isEquivEqExp hcoImpl z i) isAdmissibleInProof_14 hiso
        (fun j hj => ⟨(hp' i).1.2.1 j hj, ?_⟩) (fun l hl => ?_) j (by omega)
      · rw [hOrderDistinct] at hj
        have := (hS.2 j hj).2
        exact hG i ⟨j, by omega⟩ hj
      · apply hunit.mul_left_cancel
        rw [← (hp' i).2 l, ← hvalImpl Φ hiso.1 hn _ l (by omega)]
        exact hV i ⟨l, by omega⟩

end Arithmetic.MilnorWood.MarkedCurves.ProofTable
