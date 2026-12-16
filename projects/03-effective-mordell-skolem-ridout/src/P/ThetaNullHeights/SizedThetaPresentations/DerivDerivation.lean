module
public import P.ThetaNullHeights.SizedThetaPresentations.ConeLift
public import P.ThetaNullHeights.SizedThetaPresentations.AddSubmonoidIsOpenIsOpenAnalyticOn
public import P.ThetaNullHeights.SizedThetaPresentations.DerivVolume

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SizedThetaPresentations

open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Arithmetic.MatrixConditionSubmonoidSingleData Arithmetic.AbelianHeights Fintype
open scoped Nat

variable {g M : ℕ}

section Bounds

variable {σ : Type}

private theorem boundedDegree_126 {a b : ℕ} {P : MvPolynomial σ ℤ} (hab : a ≤ b) (h : Bounded a P) : Bounded b P :=
  (boundedDegree_2 σ σ a b P P).1 hab h

private theorem boundedDegree_83 {a : ℕ} (m : ℕ) {P : MvPolynomial σ ℤ} (hP : Bounded a P) :
    Bounded (m + a) (C (m : ℤ) * P) :=
  (boundedDegree_2 σ σ m a (C (m : ℤ)) P).2.2.2.2.2.2.1
    ((boundedDegree_2 σ σ m m 0 0).2.2.2.1 m (by simpa using (Nat.lt_two_pow_self).le)) hP

private theorem boundedDegreeCard_26 {ι : Type} [Fintype ι] {a : ℕ} (p : ι → Prop) [DecidablePred p]
    (f : ι → MvPolynomial σ ℤ) (h : ∀ i, Bounded a (f i)) :
    Bounded (a + Fintype.card ι) (∑ i, if p i then f i else 0) := by
  refine ((boundedDegree_2 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ fun i _ => ?_).1
  split_ifs
  · exact h i
  · exact (boundedDegree_2 σ σ a a 0 0).2.1

end Bounds

private theorem sumIdentity_771 {X L A B R : Type} [Fintype X] [Fintype L] [DecidableEq L] [CommRing A]
    [CommRing B] [CommRing R] (hMap_296 : A →+* B) (hMap_303 : B →+* R) (pr : X → L) (f : X → A) (w : L → R) :
    ∑ p, hMap_303 (hMap_296 (∑ x, if pr x = p then f x else 0)) * w p = ∑ x, hMap_303 (hMap_296 (f x)) * w (pr x) := by
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [apply_ite hMap_296, apply_ite hMap_303, map_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem depIdentity_90 {B K ι : Type} [CommRing B] [Field K] [Algebra B K] (D : Derivation B K K)
    (y : ι → K) {c : ι} (hc : y c ≠ 0) : ∀ (n : ℕ) (β : Fin n → ι),
    y c ^ (n + 2) * D (depInProof_12 y β / y c ^ n) =
      ∑ i, depInProof_12 y (Function.update β i c) * (y c * D (y (β i)) - y (β i) * D (y c))
  | 0, β => by simp [depInProof_12]
  | n + 1, β => by
    have ih := depIdentity_90 D y hc n (Fin.tail β)
    have hm : depInProof_12 y β = y (β 0) * depInProof_12 y (Fin.tail β) := by
      rw [depInProof_12, Fin.prod_univ_succ]
      rfl
    have e : depInProof_12 y β / y c ^ (n + 1) = y (β 0) / y c * (depInProof_12 y (Fin.tail β) / y c ^ n) := by
      rw [hm]
      field_simp
      ring
    have key : y c ^ (n + 1 + 2) * (y (β 0) / y c * D (depInProof_12 y (Fin.tail β) / y c ^ n) +
        depInProof_12 y (Fin.tail β) / y c ^ n * D (y (β 0) / y c)) =
        y (β 0) * (y c ^ (n + 2) * D (depInProof_12 y (Fin.tail β) / y c ^ n)) +
        depInProof_12 y (Fin.tail β) * y c * (y c ^ 2 * D (y (β 0) / y c)) := by
      field_simp
      ring
    have h0 : depInProof_12 y (Function.update β 0 c) = y c * depInProof_12 y (Fin.tail β) := by
      rw [depInProof_12, Fin.prod_univ_succ, Function.update_self, ← Fin.tail_update_zero β c]
      rfl
    have hs : ∀ i : Fin n, depInProof_12 y (Function.update β i.succ c) =
        y (β 0) * depInProof_12 y (Function.update (Fin.tail β) i c) := by
      intro i
      rw [depInProof_12, Fin.prod_univ_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm, ← Fin.tail_update_succ]
      rfl
    have hsum : ∑ i, y (β 0) * (depInProof_12 y (Function.update (Fin.tail β) i c) *
        (y c * D (y (Fin.tail β i)) - y (Fin.tail β i) * D (y c))) =
        ∑ i : Fin n, depInProof_12 y (Function.update β i.succ c) * (y c * D (y (β i.succ)) - y (β i.succ) * D (y c)) :=
      Finset.sum_congr rfl fun i _ => by
        rw [hs]
        simp only [Fin.tail]
        ring
    rw [e, Derivation.leibniz, smul_eq_mul, smul_eq_mul, key, ih, powEqMul_20 D (y (β 0)) hc, Fin.sum_univ_succ,
      h0, Finset.mul_sum, hsum]
    ring

theorem derivDerivation {G : ℕ → ℕ} (hG : ValuationCondition G) (hA : ArithmeticAbelianHeightsCondition_8 G) {s : ℕ} {T : ConeConeFrameData g M}
    (hL : ArithmeticAbelianHeightsCondition_13 g M) (hs : LevelCardFrameConeData T s) {N : ℕ} (inlInr : 0 < N) (hN : (G^[10] s)! ∣ N) (k : Fin T.r)
    (P : DerivDerivationVolumeMinorData (T.ConeCarrier N k) (CharZeroDerivationRankGermData g M) g (algebraMapSubalgebraOpens (g := g) M))
    (hNatDegreeLeN : ∀ j f, P.deriv j f = derivationInProof_9 j f) (hPc : P.carrierInProof_2 = subalgebraOpens_13 M)
    (hPv : P.volume = subalgebraOpens_14 g T.c) (c₀ : CharZeroDerivationRankGermData g M) (n : ℕ) (hn : n ≤ G^[21] s)
    (E : Fin g → CharZeroDerivationRankGermData g M) (j : Fin g) (β : Fin n → CharZeroDerivationRankGermData g M) :
    ∃ (C : (Fin (n + 2) → CharZeroDerivationRankGermData g M) → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (e m : ℕ),
      (∀ γ, Bounded (G^[30] s) (C γ)) ∧ e ≤ G^[30] s ∧ 0 < m ∧ m ∣ (G^[10] s)! ∧
      algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.polynomialMvPolynomial_5 m k) ^ e *
        (algebraMapSubalgebraOpens M c₀ ^ (n + 2) * P.field E j (depInProof_12 (algebraMapSubalgebraOpens (g := g) M) β / algebraMapSubalgebraOpens M c₀ ^ n)) =
        ∑ γ, algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (C γ)) * depInProof_12 (algebraMapSubalgebraOpens (g := g) M) γ := by
  classical
  choose Q hQb hQ using fun a => derivVolume hG hA hL hs k P hNatDegreeLeN hPc hPv E j a c₀
  set m : ℕ := 2 ^ g * ((G^[2] s)!) ^ 2 with hm
  set word : Fin n × (CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M) → Fin (n + 2) → CharZeroDerivationRankGermData g M :=
    fun x => Fin.append (Function.update β x.1 c₀) ![x.2.1, x.2.2] with injectiveWord
  have hgs : g ≤ s := by have := hs.level; omega
  have hmapSpan : (G^[2] s)! ≤ G^[3] s := ValuationCondition.factorialLeExp hG le_rfl
  have hDvdIdentity : m ≤ G^[5] s := by
    have h2g : 2 ^ g ≤ G^[4] s := (pow_le_pow_right₀ (by norm_num) hgs).trans
      ((ValuationCondition.powLeExp hG (i := 0) le_rfl).trans (ValuationCondition.powLeSize hG (by norm_num) le_rfl))
    have frameCondition_2 : ((G^[2] s)!) ^ 2 ≤ G^[4] s := by rw [sq]; exact ValuationCondition.mulLeMax hG hmapSpan hmapSpan
    exact ValuationCondition.mulLeMax hG h2g frameCondition_2
  have hmpos : 0 < m := by positivity
  refine ⟨fun γ => ∑ x, if word x = γ then C (m : ℤ) * Q (β x.1) x.2 else 0, 2, m, fun γ => ?_, ?_, hmpos,
    Nat.dvd_factorial hmpos (hDvdIdentity.trans (ValuationCondition.powLeSize hG (by norm_num) le_rfl)), ?_⟩
  · have hcard : Fintype.card (Fin n × (CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M)) ≤ G^[22] s := by
      rw [Fintype.card_prod (Fin n), Fintype.card_prod (CharZeroDerivationRankGermData g M) (CharZeroDerivationRankGermData g M), Fintype.card_fin]
      have hcc := hs.cardLeS_2
      have h1 : card (CharZeroDerivationRankGermData g M) * card (CharZeroDerivationRankGermData g M) ≤ G^[21] s :=
        (Nat.mul_le_mul hcc hcc).trans ((ValuationCondition.mulLeMax hG (i := 0) le_rfl le_rfl).trans
          (ValuationCondition.powLeSize hG (by norm_num) le_rfl))
      exact ValuationCondition.mulLeMax hG hn h1
    have htermImpl : ∀ x : Fin n × (CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M),
        Bounded (G^[8] s) (C (m : ℤ) * Q (β x.1) x.2) := fun x =>
      boundedDegree_126 (ValuationCondition.add_memInProof hG (hDvdIdentity.trans (ValuationCondition.powLeSize hG (by norm_num) le_rfl)) le_rfl)
        (boundedDegree_83 m (hQb (β x.1) x.2))
    exact boundedDegree_126 ((ValuationCondition.add_memInProof hG (ValuationCondition.powLeSize hG (show 8 ≤ 22 by norm_num) le_rfl) hcard).trans
      (ValuationCondition.powLeSize hG (by norm_num) le_rfl)) (boundedDegreeCard_26 _ _ htermImpl)
  · exact (show 2 ≤ 1000 by norm_num).trans ((ValuationCondition.powBoundInProof_7 hG s).trans (ValuationCondition.powLeSize hG (by norm_num) le_rfl))
  · have hDepIdentity_15 : ∀ x, depInProof_12 (algebraMapSubalgebraOpens (g := g) M) (word x) =
        depInProof_12 (algebraMapSubalgebraOpens (g := g) M) (Function.update β x.1 c₀) *
          (algebraMapSubalgebraOpens M x.2.1 * algebraMapSubalgebraOpens M x.2.2) := by
      intro x
      rw [injectiveWord]
      simp [depInProof_12, Fin.prod_univ_add, Fin.prod_univ_two]
    rw [ConeConeFrameData.algebraMapIdentity_110, depIdentity_90 (P.field E j) (algebraMapSubalgebraOpens M)
      (valueNeZero_47 M c₀) n β, sumIdentity_771 (Ideal.Quotient.mk T.cone.I)
      (algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g)) word, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc _ = (m : SubalgebraOpensCarrier g) * depInProof_12 (algebraMapSubalgebraOpens (g := g) M) (Function.update β i c₀) *
          ((m : SubalgebraOpensCarrier g) * algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.ch k)) ^ 2 *
            (algebraMapSubalgebraOpens M c₀ * P.field E j (algebraMapSubalgebraOpens M (β i)) -
              algebraMapSubalgebraOpens M (β i) * P.field E j (algebraMapSubalgebraOpens M c₀))) := by ring
      _ = _ := by
        rw [hQ (β i), Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hDepIdentity_15]
        simp only [map_mul, map_natCast]
        ring

end Arithmetic.AbelianHeights.SizedThetaPresentations
