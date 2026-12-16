module
public import P.EffectiveFunctionFields.DivisorialForms.IntermediateField
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra.NumInvSelfTheory
open MvPolynomial Arithmetic.V.EffectiveForm

namespace OptionEquivRightInstIsIntegrallyTheory

section Bounds
variable {σ : Type}

theorem boundedDegree_8 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

theorem boundedDegreeMvPolynomial_75 {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : Bounded g (C m : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ g g 0 0).2.2.2.1 m hm

theorem arithmeticEffectiveForm_10 {N e b : ℕ} (h : N ^ e ≤ b) : Bounded b (C ((N : ℤ) ^ e) : MvPolynomial σ ℤ) := by
  refine boundedDegreeMvPolynomial_75 ?_
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact h.trans (Nat.lt_two_pow_self).le

theorem boundedDegreeMvPolynomial_2 (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  have h := boundedDegreeMvPolynomial_75 (σ := σ) (g := g) (m := 1) (by simpa using Nat.one_le_two_pow)
  rwa [C_1] at h

theorem boundedDegreeMvPolynomial_3 (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) := (boundedDegree_2 σ σ g g 0 0).2.1

theorem boundedDegree_5 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) : Bounded g (-P) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.1 hP

theorem boundedDegree_3 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem boundedDegree_4 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (k : ℕ) : Bounded (k * g) (P ^ k) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

end Bounds

theorem algOfSize_4 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, boundedDegree_8 h hb, he⟩

theorem famInProof_42 {E : FieldCharZeroCharZeroQuotData} {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : g ≤ g') (hw : E.FamImpl g w) :
    E.FamImpl g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => algOfSize_4 h (hw.2.2 l)⟩

theorem algOfSizeAeval {G : ℕ → ℕ} (hS : PairFilterLogUpdateCommData G) (E : FieldCharZeroCharZeroQuotData) {ι : Type} (w : ι → E.K) {g' : ℕ}
    (hw : ∀ l, AlgOfSize g' E.y (w l)) {q : MvPolynomial ι ℤ} (hq : Bounded g' q) :
    AlgOfSize (G g') E.y (aeval w q) :=
  (hS.1.2.1 E g' ι).1 w _ hw ⟨q, 1, hq, boundedDegreeMvPolynomial_2 g', by simp, by simp⟩

theorem aevalIdentity_308 {K ι σ : Type} [CommRing K] (w : ι → K) (base : σ → MvPolynomial ι ℤ)
    (Q : MvPolynomial σ ℤ) : aeval w (aeval base Q) = aeval (fun j => aeval w (base j)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P j hP => simp only [map_mul, hP, aeval_X]

theorem aevalEqEval_47 {K ι σ : Type} [CommRing K] (w : ι → K) (base : σ → MvPolynomial ι ℤ)
    (x : MvPolynomial ι ℤ) (q : Polynomial (MvPolynomial σ ℤ)) :
    aeval w (q.eval₂ (aeval base).toRingHom x) =
      q.eval₂ (aeval fun j => aeval w (base j)).toRingHom (aeval w x) := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow]
  congr 1
  exact aevalIdentity_308 w base _

theorem aevalMembership_4 {K ι : Type} [Field K] [CharZero K] (c : ι → K) (Q : MvPolynomial ι ℤ) :
    aeval c Q ∈ subalgebraInProof_16 c := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ a
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P j hP => rw [map_mul, aeval_X]; exact mul_mem hP (Algebra.subset_adjoin ⟨j, rfl⟩)

section metricSpaceDist
variable {σ : Type}

def polynomialMvPolynomial_93 (D N : ℕ) (A : Fin D → MvPolynomial σ ℤ) : Polynomial (MvPolynomial σ ℤ) :=
  Polynomial.X ^ D - ∑ i : Fin D, Polynomial.C (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i) * Polynomial.X ^ (i : ℕ)

theorem monicEqD_5 (D N : ℕ) (A : Fin D → MvPolynomial σ ℤ) :
    (polynomialMvPolynomial_93 D N A).Monic ∧ (polynomialMvPolynomial_93 D N A).natDegree = D := by
  have hlt : (∑ i : Fin D, Polynomial.C (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i) *
      Polynomial.X ^ (i : ℕ)).degree < (Polynomial.X ^ D : Polynomial (MvPolynomial σ ℤ)).degree := by
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt _
  refine ⟨(Polynomial.monic_X_pow D).sub_of_left hlt, ?_⟩
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [polynomialMvPolynomial_93, Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]

theorem boundedDegreeCoeff_3 {D N b : ℕ} {A : Fin D → MvPolynomial σ ℤ}
    (hA : ∀ i : Fin D, Bounded b (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i)) (k : ℕ) :
    Bounded b ((polynomialMvPolynomial_93 D N A).coeff k) := by
  rw [polynomialMvPolynomial_93, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < D
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hj => by simp only [ite_eq_right_iff]; intro h; exact absurd (Fin.ext h.symm) hj)
      (by simp)]
    have hAddBound_22 : k ≠ D := by omega
    simp only [hAddBound_22, ↓reduceIte, zero_sub]
    exact boundedDegree_5 (hA ⟨k, hk⟩)
  · rw [Finset.sum_eq_zero (fun j _ => by simp only [ite_eq_right_iff]; intro h; omega), sub_zero]
    split_ifs
    · exact boundedDegreeMvPolynomial_2 b
    · exact boundedDegreeMvPolynomial_3 b

theorem evalEqZero_143 {K : Type} [CommRing K] (φ : MvPolynomial σ ℤ →+* K) {D N : ℕ} {A : Fin D → MvPolynomial σ ℤ}
    {a : Fin D → K} (hA : ∀ i, (N : K) * a i = φ (A i)) {p : K} (hp : p ^ D = ∑ i : Fin D, a i * p ^ (i : ℕ)) :
    (polynomialMvPolynomial_93 D N A).eval₂ φ ((N : K) * p) = 0 := by
  have hC : ∀ e : ℕ, φ (C ((N : ℤ) ^ e)) = (N : K) ^ e := by
    intro e
    rw [map_pow C, map_pow φ, map_natCast C, map_natCast φ]
  have htermImpl : ∀ i : Fin D, φ (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i) * ((N : K) * p) ^ (i : ℕ) =
      (N : K) ^ D * (a i * p ^ (i : ℕ)) := by
    intro i
    rw [map_mul, hC, ← hA, mul_pow]
    have hD : (N : K) ^ D = (N : K) ^ (D - 1 - (i : ℕ)) * (N : K) * (N : K) ^ (i : ℕ) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    rw [hD]
    ring
  rw [polynomialMvPolynomial_93, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  rw [Finset.sum_congr rfl fun i _ => htermImpl i, ← Finset.mul_sum, ← hp, mul_pow, sub_self]

def polynomialMvPolynomial_60 (e N : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Polynomial (MvPolynomial σ ℤ) :=
  ∑ i ∈ Finset.range (e + 1), Polynomial.C (C ((N : ℤ) ^ (e - i)) * q.coeff i) * Polynomial.X ^ i

theorem evalIdentity_369 {K : Type} [CommRing K] (φ : MvPolynomial σ ℤ →+* K) {e : ℕ} (N : ℕ)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : q.natDegree ≤ e) (x : K) :
    (polynomialMvPolynomial_60 e N q).eval₂ φ ((N : K) * x) = (N : K) ^ e * q.eval₂ φ x := by
  rw [polynomialMvPolynomial_60, Polynomial.eval₂_finsetSum, Polynomial.eval₂_eq_sum_range' φ (Nat.lt_succ_of_le hq),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow C, map_pow φ,
    map_natCast C, map_natCast φ, mul_pow]
  have he : (N : K) ^ e = (N : K) ^ (e - i) * (N : K) ^ i := by
    rw [← pow_add]
    congr 1
    omega
  rw [he]
  ring

end metricSpaceDist
end OptionEquivRightInstIsIntegrallyTheory

open OptionEquivRightInstIsIntegrallyTheory in
theorem polynomialNeAeval_2 (G : ℕ → ℕ) (hG : ValuationCondition G) (hS : PairFilterLogUpdateCommData G) (hM : ToLinearMapSmulEqZModAddRightData G) (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type)
    [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ) (hw : E.FamImpl g w) (hu : Bounded g u)
    (hζ : IsAlgebraic ℚ (aeval w u)) (M : ModelInProof (G g) w) :
    ∃ (N : ℕ) (W : Polynomial (MvPolynomial (Option (Fin M.dim)) ℤ)) (den : MvPolynomial (Fin M.dim) ℤ)
      (num : ι → Polynomial (MvPolynomial (Fin M.dim) ℤ)),
      0 < N ∧ N ≤ G^[40] g ∧ NatDegreeBoundedDegreeCondition (G^[40] g) W ∧ Bounded (G^[40] g) den ∧ den ≠ 0 ∧
      MonicNatDegreeCondition_10 (aeval w u) (fun j => aeval w (M.base j)) ((N : E.K) * aeval w M.prim) W ∧
      ∀ l, aeval (fun j => aeval w (M.base j)) den * w l =
        (num l).eval₂ (aeval fun j => aeval w (M.base j)).toRingHom ((N : E.K) * aeval w M.prim) := by
  classical
  obtain ⟨hτ, -, hwl⟩ := hw
  obtain ⟨hdim, -, hbase, hprim, hnum, hminImpl, hden⟩ := M.size
  have hg1 : g ≤ G g := (hG.valuationStrictBound_2 g).le
  have hw1 : ∀ l, AlgOfSize (G g) E.y (w l) := fun l => algOfSize_4 hg1 (hwl l)
  set t : Fin M.dim → E.K := fun j => aeval w (M.base j) with ht
  set p : E.K := aeval w M.prim with hp
  set ζ : E.K := aeval w u with aevalInProof_102
  have hqp : M.minimal.eval₂ (aeval t).toRingHom p = 0 := by
    have h := (M.polynomialMvPolynomial_33 M.minimal).2 dvd_rfl
    rw [RingHom.mem_ker, aevalEqEval_47] at h
    exact h
  obtain ⟨D, β, hD0, hDle, hβ, hRangeInclusionIdentity, hind⟩ := valueEqZero_621 hζ M.indep M.minimal M.minimalMonic hqp
  have hcompG : D ≤ G g := hDle.trans hminImpl.1
  have hβ' : ∀ i, β i ∈ gen (fun o : Option (Fin M.dim) => o.elim ζ t) :=
    fun i => IntermediateField.algebra_adjoin_le_adjoin ℚ _ (hβ i)
  have hc2Impl : ∀ o : Option (Fin M.dim), AlgOfSize (G^[2] g) E.y (o.elim ζ t) := by
    intro o
    cases o with
    | none => exact algOfSizeAeval hS E w hw1 (boundedDegree_8 hg1 hu)
    | some j => exact algOfSizeAeval hS E w hw1 (hbase j)
  have hpowImpl : ∀ i ≤ D, AlgOfSize (G^[3] g) E.y (p ^ i) := by
    intro i hi
    have hb : Bounded (G^[2] g) (M.prim ^ i) :=
      boundedDegree_8 (hG.mulLeMax (i := 1) (hi.trans hcompG) le_rfl) (boundedDegree_4 hprim i)
    have h := algOfSizeAeval hS E w (fun l => algOfSize_4 (hG.bLePow 2 g) (hwl l)) hb
    rw [map_pow] at h
    exact h
  have hcF : E.FamImpl (G^[3] g) (fun o : Option (Fin M.dim) => o.elim ζ t) := by
    refine ⟨hτ.trans (hG.bLePow 3 g), ?_, fun o => algOfSize_4 (hG.powLeSize (by norm_num) le_rfl) (hc2Impl o)⟩
    rw [Fintype.card_option, Fintype.card_fin]
    exact (Nat.succ_le_of_lt (lt_of_le_of_lt hdim (hG.valuationStrictBound_2 (G g)))).trans (hG.powLeSize (i := 2) (by norm_num) le_rfl)
  have iooCarrier_4 : E.FamImpl (G^[3] g) (fun i : Fin D => p ^ (i : ℕ)) :=
    ⟨hτ.trans (hG.bLePow 3 g), by rw [Fintype.card_fin]; exact hcompG.trans (hG.powLeSize (i := 1) (by norm_num) le_rfl),
      fun i => hpowImpl i i.2.le⟩
  have hspanImpl : p ^ D ∈ Submodule.span (gen fun o : Option (Fin M.dim) => o.elim ζ t)
      (Set.range fun i : Fin D => p ^ (i : ℕ)) := by
    have h : p ^ D = ∑ i : Fin D, (⟨-β i, neg_mem (hβ' i)⟩ : gen fun o : Option (Fin M.dim) => o.elim ζ t) •
        p ^ (i : ℕ) := by
      rw [eq_neg_of_add_eq_zero_left hRangeInclusionIdentity, Finset.sum_range (fun i => β i * p ^ i), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change -(β i * p ^ (i : ℕ)) = (-β i) * p ^ (i : ℕ)
      ring
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨a, ha, hpa⟩ := hS.1.2.2.2.2.2.1 E (G^[3] g) (Option (Fin M.dim)) (Fin D)
    (fun o : Option (Fin M.dim) => o.elim ζ t) (fun i : Fin D => p ^ (i : ℕ)) (p ^ D) hcF iooCarrier_4 (hpowImpl D le_rfl) hspanImpl
  have hFinsuppDistinct : ∀ j : Fin D, a j = -β j := by
    have h0 := hind (fun i => if h : i < D then a ⟨i, h⟩ + β i else 0)
      (fun i hi => by simp only [hi, ↓reduceDIte]; exact add_mem (ha _).1 (hβ' i)) (by
        rw [Finset.sum_range (fun i => (if h : i < D then a ⟨i, h⟩ + β i else 0) * p ^ i)]
        simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, add_mul, Finset.sum_add_distrib]
        rw [← hpa, ← Finset.sum_range (fun i => β i * p ^ i)]
        exact hRangeInclusionIdentity)
    intro j
    have h := h0 j j.2
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta] at h
    exact eq_neg_of_add_eq_zero_left h
  have h1 : AlgOfSize (G^[2] g) E.y (1 : E.K) := by
    have h := algOfSizeAeval hS E w hw1 (boundedDegreeMvPolynomial_2 (G g))
    rw [map_one] at h
    exact h
  have h0 : AlgOfSize (G^[2] g) E.y (0 : E.K) := by
    have h := algOfSizeAeval hS E w hw1 (boundedDegreeMvPolynomial_3 (G g))
    rw [map_zero] at h
    exact h
  have zModCastHom_3 : G^[2] g ≤ G^[4] g := hG.powLeSize (by norm_num) le_rfl
  have hDBound_2 : D ≤ G^[4] g := hcompG.trans (hG.powLeSize (i := 1) (by norm_num) le_rfl)
  have hFInProof_2 : E.FamImpl (G^[4] g) (fun maxNonnegative : Fin D × Fin D => if maxNonnegative.1 = maxNonnegative.2 then (1 : E.K) else 0) := by
    refine ⟨hτ.trans (hG.bLePow 4 g), ?_, fun maxNonnegative => ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin]
      exact (hG.mulLeMax (i := 1) hcompG hcompG).trans zModCastHom_3
    · show AlgOfSize (G^[4] g) E.y (if maxNonnegative.1 = maxNonnegative.2 then (1 : E.K) else 0)
      split_ifs
      · exact algOfSize_4 zModCastHom_3 h1
      · exact algOfSize_4 zModCastHom_3 h0
  have haF : E.FamImpl (G^[4] g) a :=
    ⟨hτ.trans (hG.bLePow 4 g), by rw [Fintype.card_fin]; exact hDBound_2, fun j => (ha j).2⟩
  obtain ⟨N, A, inlInr, hNle, hAb, hNoetherian⟩ := hM E (G^[4] g) (Option (Fin M.dim)) (Fin D) (Fin D)
    (fun o : Option (Fin M.dim) => o.elim ζ t) (fun maxNonnegative : Fin D × Fin D => if maxNonnegative.1 = maxNonnegative.2 then (1 : E.K) else 0) a
    (famInProof_42 (hG.powLeSize (by norm_num) le_rfl) hcF) hFInProof_2 haF (by rw [Fintype.card_fin]; exact hDBound_2)
    ⟨fun j => ⟨-β j, neg_mem (hβ j)⟩, fun s => by simp [hFinsuppDistinct s]⟩
  have hA' : ∀ s, (N : E.K) * a s = (aeval fun o : Option (Fin M.dim) => o.elim ζ t).toRingHom (A s) := by
    intro s
    rw [hNoetherian s]
    simp
  have extInProof_19 : N ≤ G^[5] g := hNle
  have hExpEqBy_7 : ∀ e ≤ G^[5] g, N ^ e ≤ G^[6] g := fun e he => hG.derivIdealSheafIterate_pow_le extInProof_19 he
  have frameInProof_25 : D ≤ G^[5] g := hcompG.trans (hG.powLeSize (i := 1) (by norm_num) le_rfl)
  have mvPolynomialInProof_45 : G g ≤ G^[5] g := hG.powLeSize (i := 1) (by norm_num) le_rfl
  have hLe_77 : ∀ x y, x ≤ G^[6] g → y ≤ G^[6] g → x + y ≤ G^[40] g :=
    fun x y hx hy => hG.up (hG.add_memInProof hx hy) (by norm_num)
  obtain ⟨maximalIdealValuation_2, hWEqPolynomial⟩ := monicEqD_5 D N A
  refine ⟨N, polynomialMvPolynomial_93 D N A, C ((N : ℤ) ^ G g) * M.den, fun l => polynomialMvPolynomial_60 (G g) N (M.num l), inlInr,
    hG.up extInProof_19 (by norm_num), ⟨?_, fun k => ?_⟩, ?_, ?_, ⟨maximalIdealValuation_2, by rw [hWEqPolynomial]; exact hD0, ?_, ?_⟩, fun l => ?_⟩
  · rw [hWEqPolynomial]
    exact hcompG.trans (hG.powLeSize (i := 1) (by norm_num) le_rfl)
  · refine boundedDegreeCoeff_3 (fun i => ?_) k
    refine boundedDegree_8 (hLe_77 _ _ le_rfl le_rfl) (boundedDegree_3 (arithmeticEffectiveForm_10 ?_) (boundedDegree_8 ?_ (hAb i)))
    · exact (Nat.pow_le_pow_right inlInr (by omega)).trans (hExpEqBy_7 D frameInProof_25)
    · exact hG.powLeSize (i := 5) (by norm_num) le_rfl
  · refine boundedDegree_8 (hLe_77 _ _ le_rfl le_rfl) (boundedDegree_3 (arithmeticEffectiveForm_10 (hExpEqBy_7 _ mvPolynomialInProof_45)) (boundedDegree_8 ?_ hden))
    exact hG.powLeSize (i := 1) (by norm_num) le_rfl
  · refine mul_ne_zero ?_ M.den_ne_zero
    rw [Ne, C_eq_zero]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 inlInr.ne')
  · exact evalEqZero_143 _ hA' hpa
  · intro R hR hEvalGt k _ ω hω
    rw [hWEqPolynomial] at hR
    have hcoefImpl : ∀ i < D, aeval (fun o : Option (Fin M.dim) => o.elim ζ t) (R.coeff i) = 0 := by
      have h := hind (fun i => aeval (fun o : Option (Fin M.dim) => o.elim ζ t) (R.coeff i) * (N : E.K) ^ i)
        (fun i _ => mul_mem (IntermediateField.algebra_adjoin_le_adjoin ℚ _ (aevalMembership_4 _ _))
          (pow_mem (natCast_mem _ N) i)) (by
          have hR' := hEvalGt
          unfold derivationInProof_2 at hR'
          rw [Polynomial.eval₂_eq_sum_range' _ hR] at hR'
          rw [← hR']
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          ring)
      intro i hi
      exact (mul_eq_zero.1 (h i hi)).resolve_right (pow_ne_zero _ (Nat.cast_ne_zero.2 inlInr.ne'))
    refine Polynomial.ext fun i => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hi : i < D
    · exact specEqZero hζ M.indep (hcoefImpl i hi) k ω hω
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  · have hdl := M.den_mul l
    rw [RingHom.mem_ker, map_sub, map_mul, aevalIdentity_308, aeval_X, aevalEqEval_47, sub_eq_zero] at hdl
    rw [evalIdentity_369 _ N (hnum l).2.1 p, ← hdl, map_mul, aeval_C]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_pow, Int.cast_natCast]
    ring

end Arithmetic.EffectiveAlgebra.NumInvSelfTheory
