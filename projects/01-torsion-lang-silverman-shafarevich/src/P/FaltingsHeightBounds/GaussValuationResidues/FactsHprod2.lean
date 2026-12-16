module
public import P.FaltingsHeightBounds.GaussValuationExtensions.DerivationHuHcardCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.UpdateCondition
open Module
open scoped NNReal

variable {F : Type} [Field F]

theorem huHcardIff (v : Valuation F ℝ≥0) (x : F) (hx : v x ≤ 1) :
    huHcard v x hx = 0 ↔ v x < 1 := by
  rw [huHcard, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one]

variable [Algebra AlgebraicClosureCarrier F] {g : ℕ}

theorem updateInProof_18 (distCone : CharZeroMatrixCondition) {v : Valuation F ℝ≥0} {T : Fin g → F} {u : F}
    (hT : OrthonormalCondition v T) (hu : v u ≤ 1) {a : Fin g → F} (ha : ∀ j, v (a j) ≤ 1)
    (hdu : KaehlerDifferential.D AlgebraicClosureCarrier F u = ∑ j, a j • KaehlerDifferential.D AlgebraicClosureCarrier F (T j)) {i : Fin g}
    (hi : v (a i) = 1) : OrthonormalCondition v (Function.update T i u) := by
  classical
  have hSumEqAddSumSdiffSingletonOfMem : a i ≠ 0 := by
    intro h
    rw [h, map_zero] at hi
    exact zero_ne_one hi
  have hCardEqBy_47 := distCone AlgebraicClosureCarrier F g
  refine ⟨?_, fun j => ?_, fun f hf => ?_⟩
  · have hind : AlgebraicIndependent AlgebraicClosureCarrier (Function.update T i u) := by
      rw [(hCardEqBy_47 (Function.update T i u)).2.1]
      have mulLeAdd : ∀ j, KaehlerDifferential.D AlgebraicClosureCarrier F (Function.update T i u j) =
          ∑ k, ((1 : Matrix (Fin g) (Fin g) F).updateRow i a) j k • KaehlerDifferential.D AlgebraicClosureCarrier F (T k) := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp [hdu, Matrix.updateRow_self]
        · simp [Function.update_of_ne hj, Matrix.updateRow_ne hj, Matrix.one_apply]
      rw [(hCardEqBy_47 T).1 1 _ _ mulLeAdd, one_mul]
      have hdetImpl : ((1 : Matrix (Fin g) (Fin g) F).updateRow i a).det = a i := by
        have h := Matrix.det_updateRow_sum (1 : Matrix (Fin g) (Fin g) F) i a
        rw [Matrix.det_one, smul_eq_mul, mul_one] at h
        rw [← h]
        congr 2
        ext k
        simp [Matrix.one_apply]
      rw [hdetImpl]
      have h1 : natDegreeIdentity AlgebraicClosureCarrier (1 : F) T ≠ 0 := (hCardEqBy_47 T).2.1.1 hT.basis.1
      have e : natDegreeIdentity AlgebraicClosureCarrier (a i) T = a i • natDegreeIdentity AlgebraicClosureCarrier 1 T := by simp [natDegreeIdentity, smul_smul]
      rw [e]
      exact smul_ne_zero hSumEqAddSumSdiffSingletonOfMem h1
    exact ((hCardEqBy_47 T).2.2 hT.basis).2.1 _ hind
  · by_cases hj : j = i
    · subst hj
      simpa using hu
    · simpa [Function.update_of_ne hj] using hT.mem j
  · obtain ⟨b, hb, hdfImpl⟩ := hT.span f hf
    refine ⟨fun j => if j = i then b i / a i else b j - b i / a i * a j, fun j => ?_, ?_⟩
    · have hbiImpl : v (b i / a i) ≤ 1 := by rw [map_div₀, hi, div_one]; exact hb i
      by_cases hj : j = i
      · simpa [hj] using hbiImpl
      · simp only [hj, if_false]
        refine (Valuation.map_sub v _ _).trans (max_le (hb j) ?_)
        rw [map_mul]
        exact mul_le_one' hbiImpl (ha j)
    · have hupd : ∀ j, (if j = i then b i / a i else b j - b i / a i * a j) •
          KaehlerDifferential.D AlgebraicClosureCarrier F (Function.update T i u j) =
          Function.update (fun j => (b j - b i / a i * a j) • KaehlerDifferential.D AlgebraicClosureCarrier F (T j)) i
            ((b i / a i) • KaehlerDifferential.D AlgebraicClosureCarrier F u) j := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [hj]
      rw [Finset.sum_congr rfl fun j _ => hupd j, Finset.sum_update_of_mem (Finset.mem_univ i), hdfImpl, hdu,
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) (fun j => b j • _),
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) (fun j => a j • _)]
      simp only [smul_add, Finset.smul_sum, smul_smul, div_mul_cancel₀ _ hSumEqAddSumSdiffSingletonOfMem, sub_smul,
        Finset.sum_sub_distrib]
      abel

theorem factsHprod (hA : PrimeCharPCondition_121) (hB : SubfieldClosureCondition_3) (hC : DerivationHuHcardCondition) : LiftConeConditionCondition_5 := by
  intro distCone scaleInProof_5 F _ _ s v g T u hT hu hpowImpl
  classical
  obtain ⟨a, ha, hdu⟩ := hT.frame.span u hu
  suffices h : ∃ i, v (a i) = 1 by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, updateInProof_18 distCone hT.frame hu ha hdu hi⟩
  by_contra hno
  push_neg at hno
  have hlt : ∀ j, v (a j) < 1 := fun j => lt_of_le_of_ne (ha j) (hno j)
  obtain ⟨D, hbalanced, hDf⟩ := hC distCone F s v g T hT.frame hT.place
  have hpvImpl : v (s.p : F) < 1 := by
    have h := hT.place.const (s.p : AlgebraicClosureCarrier)
    rw [map_natCast] at h
    rw [h]
    exact s.lt
  have hp : ((s.p : ℕ) : DepSubalgebraEndDegreeDepData v) = 0 := by
    have e : ((s.p : ℕ) : DepSubalgebraEndDegreeDepData v) = huHcard v (s.p : F) hpvImpl.le := by
      rw [huHcard, ← map_natCast (IsLocalRing.residue v.valuationSubring)]
      congr 1
    rw [e, huHcardIff]
    exact hpvImpl
  haveI : Fact s.p.Prime := ⟨s.prime⟩
  haveI : CharP (DepSubalgebraEndDegreeDepData v) s.p := (CharP.charP_iff_prime_eq_zero s.prime).2 hp
  obtain ⟨y, hy⟩ := hA (DepSubalgebraEndDegreeDepData v) s.p g (fun i => huHcard v (T i) (hT.frame.mem i)) D hbalanced
    (hB scaleInProof_5 F s v g T hT) (huHcard v u hu) fun j =>
      (hDf u hu a ha hdu j).trans ((huHcardIff v _ _).2 (hlt j))
  obtain ⟨⟨t, ht⟩, rfl⟩ := IsLocalRing.residue_surjective y
  have ht' : v t ≤ 1 := ht
  have h1 : v (u - t ^ s.p) ≤ 1 :=
    (Valuation.map_sub v _ _).trans (max_le hu (by rw [map_pow]; exact pow_le_one' ht' _))
  have e : huHcard v (u - t ^ s.p) h1 = 0 := by
    have hs : (⟨u - t ^ s.p, (v.mem_valuationSubring_iff _).2 h1⟩ : v.valuationSubring) =
        ⟨u, (v.mem_valuationSubring_iff _).2 hu⟩ - ⟨t, ht⟩ ^ s.p := Subtype.ext (by simp)
    rw [huHcard, hs, map_sub, map_pow, hy, huHcard, sub_self]
  exact absurd ((huHcardIff v _ h1).1 e) (not_lt.2 (hpowImpl t))

end Arithmetic.AbelianHeights.Dual.UpdateCondition
