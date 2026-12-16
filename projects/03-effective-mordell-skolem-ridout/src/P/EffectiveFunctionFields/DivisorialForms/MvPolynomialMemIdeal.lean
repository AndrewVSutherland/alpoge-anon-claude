module
public import P.EffectiveFunctionFields.DivisorialForms.Sized
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Fintype
open scoped Nat

variable {g M : ℕ}

private theorem boundedDegree_8 {σ : Type} {b b' : ℕ} {p : MvPolynomial σ ℤ} (h : b ≤ b') (hp : Bounded b p) :
    Bounded b' p :=
  (boundedDegree_2 σ σ b b' p p).1 h hp

private theorem weightedHomogeneousComponentSubset_2 {σ : Type} (w : σ → ℕ) (m : ℕ) (p : MvPolynomial σ ℤ) :
    (weightedHomogeneousComponent w m p).support ⊆ p.support := by
  classical
  intro d hd
  rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hd
  rw [mem_support_iff]
  split_ifs at hd
  · exact hd
  · exact absurd rfl hd

private theorem boundedDegreeWeightedHomogeneous_3 {σ : Type} (w : σ → ℕ) (m : ℕ) {b : ℕ} {p : MvPolynomial σ ℤ}
    (hp : Bounded b p) : Bounded b (weightedHomogeneousComponent w m p) := by
  classical
  refine ⟨(totalDegree_le_of_support_subset (weightedHomogeneousComponentSubset_2 w m p)).trans hp.1, le_trans ?_ hp.2⟩
  refine (Finset.sum_le_sum fun d _ => ?_).trans
    (Finset.sum_le_sum_of_subset (f := fun d => (p.coeff d).natAbs) (weightedHomogeneousComponentSubset_2 w m p))
  rw [coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private theorem finsuppBound {σ : Type} {w : σ → ℕ} {c : ℕ} (hw : ∀ i, w i ≤ c) {p : MvPolynomial σ ℤ}
    {d : σ →₀ ℕ} (hd : d ∈ p.support) : Finsupp.weight w d ≤ c * p.totalDegree := by
  rw [Finsupp.weight_apply]
  calc (d.sum fun i e => e • w i) ≤ d.sum fun _ e => c * e := by
        simp only [Finsupp.sum]
        exact Finset.sum_le_sum fun i _ => by rw [smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_right _ (hw i)
    _ = c * d.sum fun _ e => e := by simp only [Finsupp.sum, Finset.mul_sum]
    _ ≤ c * p.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hd)

private theorem pMemIdeal_5 {σ : Type} (w : σ → ℕ) {K : ℕ} {p : MvPolynomial σ ℤ}
    (hK : ∀ d ∈ p.support, Finsupp.weight w d ≤ K) {S : Set (MvPolynomial σ ℤ)}
    (hS : ∀ k ≤ K, weightedHomogeneousComponent w k p ∈ Ideal.span S) : p ∈ Ideal.span S := by
  classical
  have hsub : Function.support (fun k => weightedHomogeneousComponent w k p) ⊆
      ((Finset.range (K + 1) : Finset ℕ) : Set ℕ) := fun k hk => by
    by_contra mulIdentity_8
    refine hk (weightedHomogeneousComponent_eq_zero' k p fun d hd hdk => mulIdentity_8 ?_)
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (hdk ▸ hK d hd)))
  have hp := finsum_weightedHomogeneousComponent w p
  rw [finsum_eq_sum_of_support_subset _ hsub] at hp
  rw [← hp]
  exact Ideal.sum_mem _ fun k hk => hS k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private theorem boundedDegreeEval_2 {P : GenRootAlgebraMapWeightedData g M} {s : ℕ} (y : P.η)
    {q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℤ)} (hq : NatDegreeBoundedDegreeCondition s q) :
    Bounded (3 * s + 1) (q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.CardCarrier ℤ)) := by
  rw [Polynomial.eval₂_eq_sum_range]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have htermImpl : ∀ k ∈ Finset.range (q.natDegree + 1),
      Bounded (s + s) (rename Sum.inl (q.coeff k) * (X (Sum.inr y) : MvPolynomial P.CardCarrier ℤ) ^ k) := by
    intro k hk
    have hk' : k ≤ s := by have := Finset.mem_range.mp hk; have := hq.1; omega
    have hc : Bounded s (rename Sum.inl (q.coeff k) : MvPolynomial P.CardCarrier ℤ) :=
      (boundedDegree_2 (CharZeroDerivationRankGermData g M) P.CardCarrier s s (q.coeff k) (q.coeff k)).2.2.2.2.2.2.2.2.2.1 (hq.2 k) Sum.inl
    have hX : Bounded 1 (X (Sum.inr y) : MvPolynomial P.CardCarrier ℤ) :=
      (boundedDegree_2 P.CardCarrier P.CardCarrier 1 1 0 0).2.2.1 (Sum.inr y)
    have hBoundedDegreeIdentity : Bounded s ((X (Sum.inr y) : MvPolynomial P.CardCarrier ℤ) ^ k) :=
      boundedDegree_8 (by omega) ((boundedDegree_2 P.CardCarrier P.CardCarrier 1 1 (X (Sum.inr y)) 0).2.2.2.2.2.2.2.1 hX k)
    exact (boundedDegree_2 P.CardCarrier P.CardCarrier s s _ _).2.2.2.2.2.2.1 hc hBoundedDegreeIdentity
  have hsum := ((boundedDegree_2 P.CardCarrier ℕ (s + s) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.range (q.natDegree + 1))
    (fun k => rename Sum.inl (q.coeff k) * (X (Sum.inr y) : MvPolynomial P.CardCarrier ℤ) ^ k) htermImpl).1
  refine boundedDegree_8 ?_ hsum
  rw [Finset.card_range]
  have := hq.1
  omega

theorem mvPolynomialMemIdeal_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : ArithmeticAbelianHeightsCondition_8 G) {P : GenRootAlgebraMapWeightedData g M}
    {s : ℕ} (hP : LevelSizedElimConeData P s) :
    ∃ f : Fin (G^[2] s) → MvPolynomial P.CardCarrier ℤ,
      (∀ j, f j ∈ P.idealIdentity_3 ∧ Bounded (G^[2] s) (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.expBound e) ∧
      (∀ F ∈ P.idealIdentity_3, ∃ a : ℕ, (G^[2] s)! ^ a • F ∈ Ideal.span (Set.range f)) ∧
      ∀ y, ∃ q : Polynomial (MvPolynomial (CharZeroDerivationRankGermData g M) ℤ), q.Monic ∧ NatDegreeBoundedDegreeCondition (G^[2] s) q ∧
        q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.CardCarrier ℤ) ∈ Ideal.span (Set.range f) := by
  classical
  have hx : (s + 2) ^ (s + 2) ≤ G s := hG.2 s
  have hs2Impl : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsx : 3 * s + 2 ≤ G s := by nlinarith
  have hSubalgebraEqLeTrans : G s ≤ G^[2] s := by
    have h1 : G s + 2 ≤ (G s + 2) ^ (G s + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 (G s)
    show G s ≤ G (G s)
    omega
  obtain ⟨τ, _, yb, hyb, hfam⟩ := hP.sized
  let w : P.CardCarrier → SubalgebraOpensCarrier g := fun l => fractionRingSubalgebraOpens g (P.cardCarrier l)
  have hcard : Fintype.card P.η ≤ s := by
    have h2 := hfam.2.1
    rw [Fintype.card_sum, Fintype.card_sum] at h2
    omega
  have hFamEqBy_6 : (FieldCharZeroCharZeroQuotData.mk (SubalgebraOpensCarrier g) τ yb hyb).FamImpl s w := by
    refine ⟨hfam.1, le_trans ?_ hfam.2.1, fun l => hfam.2.2 (Sum.inl l)⟩
    rw [Fintype.card_sum (α := P.CardCarrier)]
    exact Nat.le_add_right _ _
  let arithmeticAbelianHeights_200 : FractionRingSubalgebraOpensCarrier g →+* SubalgebraOpensCarrier g := fractionRingSubalgebraOpens g
  have key : ∀ F : MvPolynomial P.CardCarrier ℤ, aeval w F = arithmeticAbelianHeights_200 (aeval P.cardCarrier F) := fun F => by
    rw [aeval_def, aeval_def, eval₂_comp_left arithmeticAbelianHeights_200]
    congr 1
    exact RingHom.ext_int _ _
  have hmem : ∀ F, F ∈ evalEqZero_4 (K := (FieldCharZeroCharZeroQuotData.mk (SubalgebraOpensCarrier g) τ yb hyb).K) w ↔ F ∈ P.idealIdentity_3 := fun F => by
    rw [RingHom.mem_ker, GenRootAlgebraMapWeightedData.idealIdentity_3, RingHom.mem_ker]
    change aeval w F = 0 ↔ _
    rw [key]
    exact map_eq_zero_iff arithmeticAbelianHeights_200 (fractionRingSubalgebraOpens g).injective
  obtain ⟨f₀, hf₀, hsatImpl⟩ := hT.2.2.1 (FieldCharZeroCharZeroQuotData.mk (SubalgebraOpensCarrier g) τ yb hyb) s P.CardCarrier w hFamEqBy_6
  choose q hqm hqb hMaximalIdealIdentity using hP.integral
  let base : Fin (G s) ⊕ P.η → MvPolynomial P.CardCarrier ℤ :=
    Sum.elim f₀ fun y => (q y).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))
  have hBaseEqBy_4 : ∀ b, base b ∈ P.idealIdentity_3 := by
    rintro (j | y)
    · exact (hmem _).1 (hf₀ j).1
    · exact hMaximalIdealIdentity y
  have hbase : ∀ b, Bounded (G s) (base b) := by
    rintro (j | y)
    · exact (hf₀ j).2
    · exact boundedDegree_8 (by omega) (boundedDegreeEval_2 y (hqb y))
  have hw : ∀ i, P.expBound i ≤ s + 1 := by
    rintro (a | y)
    · show 1 ≤ s + 1
      omega
    · exact (hP.weight y).trans (Nat.le_succ s)
  let ι := (Fin (G s) ⊕ P.η) × Fin ((s + 1) * G s + 1)
  let comp : ι → MvPolynomial P.CardCarrier ℤ := fun i => weightedHomogeneousComponent P.expBound (i.2 : ℕ) (base i.1)
  have hCardEqHbound : Fintype.card ι ≤ G^[2] s := by
    have hc : Fintype.card ι = (G s + Fintype.card P.η) * ((s + 1) * G s + 1) := by
      simp [ι, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    rw [hc]
    set x := G s
    have h1 : x + Fintype.card P.η ≤ (x + 2) ^ 2 := by nlinarith
    have h2 : (s + 1) * x + 1 ≤ (x + 2) ^ 2 := by nlinarith
    have h3 : (x + 2) ^ 2 * (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h4 := hG.2 x
    show _ ≤ G x
    exact (Nat.mul_le_mul h1 h2).trans (h3.trans h4)
  let e := Fintype.equivFin ι
  let f : Fin (G^[2] s) → MvPolynomial P.CardCarrier ℤ := fun j =>
    if h : (j : ℕ) < Fintype.card ι then comp (e.symm ⟨j, h⟩) else 0
  have hf_comp : ∀ i, comp i ∈ Set.range f := fun i => by
    refine ⟨⟨e i, (e i).2.trans_le hCardEqHbound⟩, ?_⟩
    show (if h : ((e i : ℕ)) < Fintype.card ι then comp (e.symm ⟨e i, h⟩) else 0) = comp i
    rw [dite_eq_left (e i).2]
    simp
  have hBaseIdentity_14 : ∀ b, base b ∈ Ideal.span (Set.range f) := fun b =>
    pMemIdeal_5 P.expBound (K := (s + 1) * G s)
      (fun d hd => (finsuppBound hw hd).trans (Nat.mul_le_mul_left _ (hbase b).1))
      fun k hk => Ideal.subset_span (hf_comp (b, ⟨k, Nat.lt_succ_of_le hk⟩))
  refine ⟨f, fun j => ?_, fun F hF => ?_, fun y => ?_⟩
  · by_cases h : (j : ℕ) < Fintype.card ι
    · have hFEqMvPolynomial : f j = comp (e.symm ⟨j, h⟩) := dite_eq_left h
      rw [hFEqMvPolynomial]
      exact ⟨P.weightedHomogeneousComponentMem (hBaseEqBy_4 _) _,
        boundedDegreeWeightedHomogeneous_3 _ _ (boundedDegree_8 hSubalgebraEqLeTrans (hbase _)),
        ⟨_, weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩⟩
    · have hFEqMvPolynomial : f j = 0 := dite_eq_right h
      rw [hFEqMvPolynomial]
      exact ⟨zero_mem _, (boundedDegree_2 P.CardCarrier P.CardCarrier (G^[2] s) 0 0 0).2.1,
        ⟨0, isWeightedHomogeneous_zero _ _ _⟩⟩
  · obtain ⟨a, ha⟩ := hsatImpl F ((hmem F).2 hF)
    obtain ⟨c, hc⟩ : (G s)! ∣ (G^[2] s)! := Nat.factorial_dvd_factorial hSubalgebraEqLeTrans
    have hle : Ideal.span (Set.range f₀) ≤ Ideal.span (Set.range f) :=
      Ideal.span_le.2 (Set.range_subset_iff.2 fun j => hBaseIdentity_14 (Sum.inl j))
    refine ⟨a, ?_⟩
    rw [hc, mul_pow, mul_comm ((G s)! ^ a), mul_smul]
    exact nsmul_mem (hle ha) _
  · exact ⟨q y, hqm y, ⟨(hqb y).1.trans (by omega), fun k => boundedDegree_8 (by omega) ((hqb y).2 k)⟩,
      hBaseIdentity_14 (Sum.inr y)⟩

end Arithmetic.AbelianHeights.SizedThetaPresentations
