import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

namespace RangeBoundTopCondition

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem valuationIdentityEqZero_26 {k K : Type} [Field k] [Field K] [Algebra k K] (x : PlaceImpl k K) : x.valuationIdentity (0 : K) = 0 := by
  unfold PlaceImpl.valuationIdentity
  rw [ite_eq_left_of_eq_true _ _ (eq_true x.R.zero_mem)]
  unfold PlaceImpl.sSupIsLocalRing
  have hs : {n : ℕ | ∃ h : (0 : K) ∈ x.R, (⟨0, h⟩ : x.R) ∈ (IsLocalRing.maximalIdeal x.R) ^ n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨x.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs]
  simp

theorem placeCondition_7 (x : PlaceImpl Ω F) {a : F} (ha : a ∈ x.R) : x.oneLeFinrank 0 a := by
  right
  unfold PlaceImpl.valuationIdentity
  rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
  exact Nat.cast_nonneg _

omit [Algebra L Ω] in
theorem placeOneMemMem {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) (β : S.endInProof) {ω : F} (hω : ω = 1 ∨ ω = -1) : ω ∈ M.idealMvPowerSeries β := by
  have hvImpl : ∀ i, M.v i ω ≤ 1 := fun i => by rcases hω with rfl | rfl <;> simp
  have hR : ∀ x : PlaceImpl Ω F, ω ∈ x.R := fun x => by
    rcases hω with rfl | rfl
    · exact x.R.one_mem
    · exact x.R.neg_mem _ x.R.one_mem
  exact ⟨fun x _ => placeCondition_7 x (hR x), hvImpl _, hvImpl _⟩

theorem normIdentity_64 {ω : F} (hω : ω = 1 ∨ ω = -1) : ω * ω = 1 := by
  rcases hω with rfl | rfl <;> simp

theorem parEqOne {b : Valuation Ω ℝ≥0} {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} (hM : ValuationEtaleCoordinatesSlopePar b M) (β : S.endInProof) :
    M.v β.1 (M.par β) = 1 := by
  have hle : M.v β.1 (M.par β) ≤ 1 := (hM.par β).1.2.1
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have h0 : M.red β.1 (M.par β) = 0 := (hM.polynomialIdentityEqZero β.1 _ hle).mpr hlt
  have h1 := (hM.par β).2.1
  rw [h0, valuationIdentityEqZero_26] at h1
  exact absurd h1 zero_ne_one

theorem topEqPar {b : Valuation Ω ℝ≥0} {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} (hM : ValuationEtaleCoordinatesSlopePar b M) {β : S.endInProof}
    (hβ : β ∈ S.rangeBound) : M.v β.1 (M.par (S.topInProof β)) < 1 := by
  obtain ⟨c, -, hc, hpc⟩ := (hM.par β).2.2 hβ
  have h := congrArg (M.v β.1) hpc
  rw [map_mul, parEqOne hM β, one_mul, hM.ext] at h
  rw [h]
  exact hc

theorem valuationEqOne_27 (w : Valuation F ℝ≥0) {ω : F} (hω : ω = 1 ∨ ω = -1) : w ω = 1 := by
  rcases hω with rfl | rfl <;> simp

theorem parEqOne_2 {b : Valuation Ω ℝ≥0} {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} (hM : ValuationEtaleCoordinatesSlopePar b M) {β : S.endInProof}
    (hβ : β ∈ S.rangeBound) {ω : F} (hω : ω = 1 ∨ ω = -1) :
    M.v β.1 (M.par β + ω * M.par (S.topInProof β)) = 1 := by
  have hlt : M.v β.1 (ω * M.par (S.topInProof β)) < M.v β.1 (M.par β) := by
    rw [map_mul, valuationEqOne_27 _ hω, one_mul, parEqOne hM β]
    exact topEqPar hM hβ
  rw [Valuation.map_add_eq_of_lt_left _ hlt, parEqOne hM β]

theorem redIdentity_28 {b : Valuation Ω ℝ≥0} {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} (hM : ValuationEtaleCoordinatesSlopePar b M) {β : S.endInProof}
    (hβ : β ∈ S.rangeBound) {ω : F} (hω : ω = 1 ∨ ω = -1) :
    M.red β.1 (M.par β + ω * M.par (S.topInProof β)) = M.red β.1 (M.par β) := by
  have hlt : M.v β.1 (ω * M.par (S.topInProof β)) < 1 := by
    rw [map_mul, valuationEqOne_27 _ hω, one_mul]
    exact topEqPar hM hβ
  rw [hM.polynomialIdentityIdentity_2 β.1 _ _ (parEqOne hM β).le hlt.le, (hM.polynomialIdentityEqZero β.1 _ hlt.le).mpr hlt, add_zero]

def both {S : FintFieldAlgRedData L} (P : Finset S.endInProof) : Finset S.endInProof := P ∪ P.image S.topInProof

theorem bothIff {S : FintFieldAlgRedData L} (P : Finset S.endInProof) (β : S.endInProof) : β ∈ both P ↔ β ∈ P ∨ S.topInProof β ∈ P := by
  unfold both
  rw [Finset.mem_union, Finset.mem_image]
  refine or_congr Iff.rfl ⟨fun ⟨γ, hγ, h⟩ => ?_, fun h => ⟨S.topInProof β, h, S.hTopIdentity β⟩⟩
  rw [← h, S.hTopIdentity]
  exact hγ

theorem rangeBoundIffTop_2 {S : FintFieldAlgRedData L} (β : S.endInProof) : β ∈ S.rangeBound ↔ S.topInProof β ≠ β := by
  unfold FintFieldAlgRedData.rangeBound
  rw [Set.Finite.mem_toFinset]
  rfl

theorem rangeBoundMembership_2 {S : FintFieldAlgRedData L} {P : Finset S.endInProof} (hP : P ⊆ S.rangeBound) {β : S.endInProof} (h : β ∈ P ∨ S.topInProof β ∈ P) :
    β ∈ S.rangeBound := by
  rcases h with h | h
  · exact hP h
  · have h' := (rangeBoundIffTop_2 _).mp (hP h)
    rw [S.hTopIdentity] at h'
    exact (rangeBoundIffTop_2 _).mpr fun e => h' e.symm

theorem topIff_3 {S : FintFieldAlgRedData L} {P : Finset S.endInProof} {β : S.endInProof} :
    (S.topInProof β ∈ P ∨ S.topInProof (S.topInProof β) ∈ P) ↔ (β ∈ P ∨ S.topInProof β ∈ P) := by
  rw [S.hTopIdentity, or_comm]

end RangeBoundTopCondition

open _root_.Arithmetic.Parshin.CanonicalClassInequality.RangeBoundTopCondition in
theorem spanCondition_3 : SpanCondition_3 := by
  intro k prodEqZero L Ω F _ _ _ _ _ _ t hB X b S M hM P hP ω hω q hq
  have hK := k.scaleInProof hB hM
  have hvImpl : ∀ β, M.v β.1 (q β) = 1 := by
    intro β
    rw [hq]
    split_ifs with h
    · exact parEqOne_2 hM (rangeBoundMembership_2 hP h) hω
    · exact map_one _
  have hNeInProof : ∀ β, q β ≠ 0 := fun β h0 => by
    have := hvImpl β
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have hslImpl : ∀ β, M.idealInProof Ω β (q β) = if β ∈ both P then 1 else 0 := by
    intro β
    by_cases h : β ∈ P ∨ S.topInProof β ∈ P
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((bothIff P β).mpr h))]
      have h1 : M.v β.1 ((1 : Ω) • q β) = 1 := by rw [one_smul]; exact hvImpl β
      rw [hK.qEqIdeal β _ 1 h1, one_smul, hq, ite_eq_left_of_eq_true _ _ (eq_true h), redIdentity_28 hM (rangeBoundMembership_2 hP h) hω]
      exact (hM.par β).2.1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((bothIff P β).mp h')), hq,
        ite_eq_right_of_eq_false _ _ (eq_false h)]
      simpa using hK.submoduleInProof_136 β 1 one_ne_zero
  have hord1 : ∀ x : PlaceImpl Ω F, x.valuationIdentity (1 : F) = 0 := fun x => by
    simpa using k.aevalEqAlgebraMap.ratFunc Ω F x 1 one_ne_zero
  refine ⟨⟨hNeInProof, fun β => ?_, fun i P₁ P₂ => by rw [hvImpl ⟨i, P₁⟩, hvImpl ⟨i, P₂⟩], ?_⟩, fun i => ?_⟩
  ·
    rw [hq, hq]
    by_cases h : β ∈ P ∨ S.topInProof β ∈ P
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (topIff_3.mpr h)), ite_eq_left_of_eq_true _ _ (eq_true h), S.hTopIdentity]
      have hq0Impl : M.par β + ω * M.par (S.topInProof β) ≠ 0 := by
        have := hNeInProof β
        rwa [hq, ite_eq_left_of_eq_true _ _ (eq_true h)] at this
      have he : M.par (S.topInProof β) + ω * M.par β = ω * (M.par β + ω * M.par (S.topInProof β)) := by
        rw [mul_add, ← mul_assoc, normIdentity_64 hω, one_mul, add_comm]
      rw [he, mul_div_assoc, div_self hq0Impl, mul_one]
      exact placeOneMemMem M β hω
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h (topIff_3.mp h')), ite_eq_right_of_eq_false _ _ (eq_false h),
        div_one]
      exact placeOneMemMem M β (Or.inl rfl)
  ·
    have hfin : ∀ β, {x : PlaceImpl Ω F | x.valuationIdentity (q β) ≠ 0}.Finite := fun β => by
      simpa using ((prodEqZero.mul L Ω F t hB X b S M hM).1 (q β) (hNeInProof β)).1.fin
    refine (Set.Finite.biUnion (Finset.finite_toSet (both P)) fun β _ => hfin β).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨M.sp x, ?_, hx⟩
    by_contra h
    rw [hq, ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ((bothIff P _).mpr h')), hord1] at hx
    exact hx rfl
  ·
    set D := wittVectorIdeal M q i with hD
    have polynomialInProof_117 : ∀ P' : PlaceImpl L (S.K i), D P' = 0 ∨ (D P' = -1 ∧ (⟨i, P'⟩ : S.endInProof) ∈ both P) := by
      intro P'
      rw [hD]
      unfold wittVectorIdeal EqnLocallyOpensToBaseData.wittVector_11
      split_ifs with hf
      · rw [Finsupp.ofSupportFinite_coe, hslImpl ⟨i, P'⟩]
        split_ifs with hm
        · exact Or.inr ⟨rfl, hm⟩
        · exact Or.inl (by simp)
      · exact Or.inl rfl
    have hdegImpl : arithmeticInProof_19 M q i = ∑ P' ∈ D.support, D P' := rfl
    have hsum : ∑ P' ∈ D.support, D P' = ∑ P' ∈ D.support, (-1 : ℤ) := by
      refine Finset.sum_congr rfl fun P' hP' => ?_
      rcases polynomialInProof_117 P' with h | h
      · exact absurd h (Finsupp.mem_support_iff.mp hP')
      · exact h.1
    have hcard : D.support.card ≤ S.val i := by
      unfold FintFieldAlgRedData.val
      refine Finset.card_le_card_of_injOn (fun P' => (⟨i, P'⟩ : S.endInProof)) ?_ ?_
      · intro P' hP'
        rcases polynomialInProof_117 P' with h | h
        · exact absurd h (Finsupp.mem_support_iff.mp hP')
        · rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨rangeBoundMembership_2 hP ((bothIff P _).mp h.2), rfl⟩
      · intro P₁ _ P₂ _ h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    rw [hdegImpl, hsum, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one, neg_le_neg_iff]
    exact_mod_cast hcard

end Arithmetic.Parshin.CanonicalClassInequality
