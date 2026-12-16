module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.CoeToRingHomAeval
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.LiftCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace PointConditionCondition_2
open MvPolynomial Arithmetic.V.EffectiveForm

variable {E ι : Type} [Field E] {r : ℕ}

abbrev ArithmeticHyperbolicCarrier (r : ℕ) (ι : Type) : Type := (ℕ × (Fin r →₀ ℕ)) ⊕ (Fin r × ι)

def elimCoeff_3 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) : ArithmeticHyperbolicCarrier r ι → E :=
  Sum.elim (fun a => (P.coeff a.1).coeff a.2) fun a => ℓ a.1 a.2

def specialiseImpl (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) :
    MvPolynomial (ι ⊕ ArithmeticHyperbolicCarrier r ι) ℤ →+* MvPolynomial ι E :=
  (map (aeval (elimCoeff_3 ℓ P)).toRingHom).comp (sumAlgEquiv ℤ ι (ArithmeticHyperbolicCarrier r ι)).toRingEquiv.toRingHom

theorem specialiseIdentity (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (i : ι) :
    specialiseImpl ℓ P (X (.inl i)) = X i := by
  simp [specialiseImpl, sumAlgEquiv_X_inl]

theorem specialiseEqElimCoeff (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (a : ArithmeticHyperbolicCarrier r ι) :
    specialiseImpl ℓ P (X (.inr a)) = C (elimCoeff_3 ℓ P a) := by
  simp [specialiseImpl, sumAlgEquiv_X_inr]

variable [Fintype ι]

def mvPolynomialInProof_287 (j : Fin r) : MvPolynomial (ι ⊕ ArithmeticHyperbolicCarrier r ι) ℤ :=
  ∑ i, X (.inr (.inr (j, i))) * X (.inl i)

def mvPolynomialInProof_800 (t : ι → ℕ) : MvPolynomial (ι ⊕ ArithmeticHyperbolicCarrier r ι) ℤ :=
  ∑ i, (t i : MvPolynomial (ι ⊕ ArithmeticHyperbolicCarrier r ι) ℤ) * X (.inl i)

def mvPolynomialInProof_354 (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) : MvPolynomial (ι ⊕ ArithmeticHyperbolicCarrier r ι) ℤ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), ∑ α ∈ (P.coeff k).support,
    X (.inr (.inl (k, α))) * (∏ j ∈ α.support, mvPolynomialInProof_287 j ^ α j) * mvPolynomialInProof_800 t ^ k

theorem rangeIdentity_170 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) :
    hNeBoundedDegree ℓ P t = ∑ k ∈ Finset.range (P.natDegree + 1), ∑ α ∈ (P.coeff k).support,
      C ((P.coeff k).coeff α) * (∏ j ∈ α.support, natDegreeIdentity ℓ j ^ α j) * mvPolynomialInProof_328 t ^ k := by
  rw [hNeBoundedDegree, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def, eval₂_eq, Finset.sum_mul, algebraMap_eq]

theorem specialiseIdentity_2 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) :
    specialiseImpl ℓ P (mvPolynomialInProof_354 P t) = hNeBoundedDegree ℓ P t := by
  have hf : ∀ j, specialiseImpl ℓ P (mvPolynomialInProof_287 j) = natDegreeIdentity ℓ j := fun j => by
    simp [mvPolynomialInProof_287, natDegreeIdentity, specialiseIdentity, specialiseEqElimCoeff, elimCoeff_3]
  have hg : specialiseImpl ℓ P (mvPolynomialInProof_800 t) = mvPolynomialInProof_328 t := by
    simp [mvPolynomialInProof_800, mvPolynomialInProof_328, specialiseIdentity]
  rw [rangeIdentity_170]
  simp only [mvPolynomialInProof_354, map_sum, map_mul, map_prod, map_pow, specialiseEqElimCoeff, hf, hg]
  rfl

theorem coeffEqAeval_10 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) (β : ι →₀ ℕ) :
    (hNeBoundedDegree ℓ P t).coeff β =
      aeval (elimCoeff_3 ℓ P) ((sumAlgEquiv ℤ ι (ArithmeticHyperbolicCarrier r ι) (mvPolynomialInProof_354 P t)).coeff β) := by
  rw [← specialiseIdentity_2]
  exact coeff_map _ _ _

private theorem totalDegreeBound_15 {q : MvPolynomial (Fin r) E} {α : Fin r →₀ ℕ} (hα : α ∈ q.support)
    (j : Fin r) : α j ≤ q.totalDegree := by
  refine le_trans ?_ (le_totalDegree hα)
  by_cases h : j ∈ α.support
  · exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) h
  · rw [Finsupp.mem_support_iff, not_not] at h
    rw [h]
    exact Nat.zero_le _

private theorem supportLeTotalDegree {q : MvPolynomial (Fin r) E} {m : ℕ} (hq : q.totalDegree ≤ m) :
    q.support.card ≤ (m + 1) ^ r := by
  have h := Finset.card_le_card_of_injOn (s := q.support) (t := (Finset.univ : Finset (Fin r → Fin (m + 1))))
    (fun α j => (⟨α j % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1))) (fun _ _ => Finset.mem_univ _) ?_
  · simpa using h
  intro α hα α' hα' he
  ext j
  have h1 := (totalDegreeBound_15 (Finset.mem_coe.1 hα) j).trans hq
  have h2 := (totalDegreeBound_15 (Finset.mem_coe.1 hα') j).trans hq
  have := congrArg Fin.val (congrFun he j)
  dsimp only at this
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

theorem boundedDegreeMvPolynomial_89 {m : ℕ} (hι : Fintype.card ι ≤ m) (j : Fin r) :
    Bounded (m + 2) (mvPolynomialInProof_287 (ι := ι) j) := by
  unfold mvPolynomialInProof_287
  refine ValuationConditionPointCondition.boundedDegree ?_ (LiftCondition_7.boundedDegreeMembership_2 Finset.univ _ fun i _ =>
    LiftCondition_7.boundedDegree_3 (ValuationConditionPointCondition.boundedDegreeMvPolynomial _) (ValuationConditionPointCondition.boundedDegreeMvPolynomial _))
  rw [Finset.card_univ]
  omega

theorem boundedDegreeMvPolynomial_66 {m : ℕ} (hι : Fintype.card ι ≤ m) {t : ι → ℕ} (ht : ∀ i, t i ≤ m) :
    Bounded (2 * m + 1) (mvPolynomialInProof_800 (r := r) t) := by
  unfold mvPolynomialInProof_800
  refine ValuationConditionPointCondition.boundedDegree ?_ (LiftCondition_7.boundedDegreeMembership_2 Finset.univ _ fun i _ =>
    LiftCondition_7.boundedDegree_3 (g := m) ?_ (ValuationConditionPointCondition.boundedDegreeMvPolynomial _))
  · rw [Finset.card_univ]
    omega
  · have h := ValuationConditionPointCondition.boundedDegreeMvPolynomial_4 (σ := ι ⊕ ArithmeticHyperbolicCarrier r ι) (g := m) (t i : ℤ)
      (by rw [Int.natAbs_natCast]; exact (ht i).trans (Nat.lt_two_pow_self).le)
    rwa [map_natCast] at h

private theorem cardLePow (m : ℕ) :
    1 + m * (m * (m + 2)) + m * (2 * m + 1) + (m + 1) ^ m + (m + 1) ≤ (m + 2) ^ (m + 4) := by
  have h1 : (m + 1) ^ m ≤ (m + 2) ^ m := Nat.pow_le_pow_left (by omega) m
  obtain ⟨a, ha⟩ : ∃ a, (m + 2) ^ m = a + 1 := ⟨(m + 2) ^ m - 1, by have := Nat.one_le_pow m (m + 2) (by omega); omega⟩
  have hX : 1 ≤ (m + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h4 : a ≤ a * (m + 2) ^ 4 := Nat.le_mul_of_pos_right a hX
  have h5 : 1 + m * (m * (m + 2)) + m * (2 * m + 1) + (m + 1) ≤ (m + 2) ^ 4 := by
    nlinarith [Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
  rw [pow_add, ha]
  rw [ha] at h1
  nlinarith

theorem boundedDegreeMvPolynomial_26 {m : ℕ} {P : Polynomial (MvPolynomial (Fin r) E)} {t : ι → ℕ} (hr : r ≤ m)
    (hι : Fintype.card ι ≤ m) (ht : ∀ i, t i ≤ m) (hNatDegreeLeN : P.natDegree ≤ m) (hPc : ∀ k, (P.coeff k).totalDegree ≤ m) :
    Bounded ((m + 2) ^ (m + 4)) (mvPolynomialInProof_354 P t) := by
  refine ValuationConditionPointCondition.boundedDegree (cardLePow m) ?_
  unfold mvPolynomialInProof_354
  have htermImpl : ∀ k ∈ Finset.range (P.natDegree + 1), ∀ α ∈ (P.coeff k).support,
      Bounded (1 + m * (m * (m + 2)) + m * (2 * m + 1))
        (X (.inr (.inl (k, α))) * (∏ j ∈ α.support, mvPolynomialInProof_287 (ι := ι) j ^ α j) * mvPolynomialInProof_800 t ^ k) := by
    intro k hk α hα
    have hk' : k ≤ m := by
      have := Finset.mem_range.1 hk
      omega
    have hprodImpl : Bounded (m * (m * (m + 2))) (∏ j ∈ α.support, mvPolynomialInProof_287 (ι := ι) j ^ α j) := by
      refine ValuationConditionPointCondition.boundedDegree ?_ (ValuationConditionPointCondition.boundedDegreeMembership_3 α.support _ fun j _ =>
        ValuationConditionPointCondition.boundedDegree (Nat.mul_le_mul_right _ ((totalDegreeBound_15 hα j).trans (hPc k)))
          (LiftCondition_7.boundedDegree_4 (boundedDegreeMvPolynomial_89 hι j) (α j)))
      refine Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans ?_)
      simpa using hr
    have hspecInProof : Bounded (m * (2 * m + 1)) (mvPolynomialInProof_800 (r := r) t ^ k) :=
      ValuationConditionPointCondition.boundedDegree (Nat.mul_le_mul_right _ hk') (LiftCondition_7.boundedDegree_4 (boundedDegreeMvPolynomial_66 hι ht) k)
    exact LiftCondition_7.boundedDegree_3 (LiftCondition_7.boundedDegree_3 (ValuationConditionPointCondition.boundedDegreeMvPolynomial _) hprodImpl) hspecInProof
  have hinner : ∀ k ∈ Finset.range (P.natDegree + 1),
      Bounded (1 + m * (m * (m + 2)) + m * (2 * m + 1) + (m + 1) ^ m) (∑ α ∈ (P.coeff k).support,
        X (.inr (.inl (k, α))) * (∏ j ∈ α.support, mvPolynomialInProof_287 (ι := ι) j ^ α j) * mvPolynomialInProof_800 t ^ k) :=
    fun k hk => ValuationConditionPointCondition.boundedDegree
      (Nat.add_le_add_left ((supportLeTotalDegree (hPc k)).trans (Nat.pow_le_pow_right (Nat.succ_pos m) hr)) _)
      (LiftCondition_7.boundedDegreeMembership_2 _ _ (htermImpl k hk))
  refine ValuationConditionPointCondition.boundedDegree ?_ (LiftCondition_7.boundedDegreeMembership_2 _ _ hinner)
  rw [Finset.card_range]
  omega

theorem totalDegreeLePow {m : ℕ} (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ)
    (hNatDegreeLeN : P.natDegree ≤ m) (hPc : ∀ k, (P.coeff k).totalDegree ≤ m) : (hNeBoundedDegree ℓ P t).totalDegree ≤ 2 * m := by
  have hform : ∀ j, (natDegreeIdentity ℓ j).totalDegree ≤ 1 := fun j => totalDegree_finsetSum_le fun i _ =>
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  have hspecInProof : (mvPolynomialInProof_328 (E := E) t).totalDegree ≤ 1 := totalDegree_finsetSum_le fun i _ =>
    (totalDegree_mul _ _).trans (by rw [← map_natCast (C (σ := ι)), totalDegree_C, totalDegree_X])
  rw [rangeIdentity_170]
  refine totalDegree_finsetSum_le fun k hk => totalDegree_finsetSum_le fun α hα => ?_
  have hk' : k ≤ m := by
    have := Finset.mem_range.1 hk
    omega
  have h1 : (C ((P.coeff k).coeff α) * ∏ j ∈ α.support, natDegreeIdentity ℓ j ^ α j).totalDegree ≤ m := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun j _ =>
      (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (α j) (hform j))).trans ?_)
    exact (le_totalDegree hα).trans (hPc k)
  have h2 : (mvPolynomialInProof_328 t ^ k).totalDegree ≤ m :=
    (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left k hspecInProof).trans (by omega))
  exact (totalDegree_mul _ _).trans (by omega)

private theorem algOfSize {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, hH⟩ := hx
  exact ⟨H, h0, ValuationConditionPointCondition.boundedDegree h hb, hH⟩

theorem totalDegreeLeAlgOfSize {G : ℕ → ℕ} (hG : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (B : FieldCharZeroCharZeroQuotData) {E ι : Type} [Field E]
    [Algebra E B.K] [Fintype ι] {r m : ℕ} (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ)
    (hr : r ≤ m) (hι : Fintype.card ι ≤ m) (ht : ∀ i, t i ≤ m) (hNatDegreeLeN : P.natDegree ≤ m)
    (hPc : ∀ k, (P.coeff k).totalDegree ≤ m) (hℓ : ∀ k i, AlgOfSize m B.y (algebraMap E B.K (ℓ k i)))
    (hPs : ∀ k α, AlgOfSize m B.y (algebraMap E B.K ((P.coeff k).coeff α))) :
    (hNeBoundedDegree ℓ P t).totalDegree ≤ 2 * m ∧
      ∀ β, AlgOfSize (G ((m + 2) ^ (m + 4))) B.y (algebraMap E B.K ((hNeBoundedDegree ℓ P t).coeff β)) := by
  refine ⟨totalDegreeLePow ℓ P t hNatDegreeLeN hPc, fun β => ?_⟩
  have hmgImpl : m ≤ (m + 2) ^ (m + 4) := le_trans (by omega) (cardLePow m)
  have hw : ∀ v, AlgOfSize ((m + 2) ^ (m + 4)) B.y (algebraMap E B.K (elimCoeff_3 ℓ P v)) := by
    rintro (⟨k, α⟩ | ⟨j, i⟩)
    · exact algOfSize hmgImpl (hPs k α)
    · exact algOfSize hmgImpl (hℓ j i)
  refine (hG B _ (ArithmeticHyperbolicCarrier r ι)).1 _ _ hw ⟨(sumAlgEquiv ℤ ι (ArithmeticHyperbolicCarrier r ι) (mvPolynomialInProof_354 P t)).coeff β, 1,
    ValuationConditionPointCondition.boundedDegreeSumAlgEquiv (boundedDegreeMvPolynomial_26 hr hι ht hNatDegreeLeN hPc) β, ?_, by simp, ?_⟩
  · simpa using ValuationConditionPointCondition.boundedDegreeMvPolynomial_4 (σ := ArithmeticHyperbolicCarrier r ι) (g := (m + 2) ^ (m + 4)) 1 (by simp [Nat.one_le_two_pow])
  · rw [map_one, one_mul, coeffEqAeval_10, ← aeval_algebraMap_apply]
    rfl

end PointConditionCondition_2
end Corollaries.LogCotangent
