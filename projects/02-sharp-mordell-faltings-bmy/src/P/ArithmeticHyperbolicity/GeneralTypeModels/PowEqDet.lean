import P.ArithmeticHyperbolicity.PluriformHeightBounds.CountSize2
import P.ArithmeticHyperbolicity.BirationalValuations.Restrict

noncomputable section

open Arithmetic.V.SchemeSetting Arithmetic.SubmoduleSubmoduleCondition_3.TranscendentalXRatFuncTheory

namespace Arithmetic.GeneralTypeModels.SquarefreeIffAssociatedUnitMulLeftTheory

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : Model L K} {b : Fin (X.M + 1)}

theorem defaultIff {R : Set K} {ι : Type} [Fintype ι] [Unique ι] (z : ι → K) (w : K) :
    w ∈ isUnitGtElim R z ↔ ∃ c ∈ R, w = c * z default :=
  ⟨fun ⟨c, hc, h⟩ => ⟨c default, hc _, by simpa using h⟩, fun ⟨c, hc, h⟩ => ⟨fun _ => c, fun _ => hc, by simpa using h⟩⟩

theorem localRingIdentity_8 (q : PrimeSpectrum (X.chartImpl b)) (g : X.chartImpl b) (hg : g ∈ q.asIdeal)
    (h : ∀ a ∈ q.asIdeal, ∃ t ∉ q.asIdeal, ∃ c, t * a = c * g) : isUnitGtElim (X.localRingImpl b q) ![(g : K)] = idealMvPolynomial_11 X b q := by
  ext w
  rw [defaultIff]
  constructor
  · rintro ⟨c, ⟨s, hs, hc⟩, rfl⟩
    exact ⟨s, ⟨_, hc⟩ * g, hs, q.asIdeal.mul_mem_left _ hg, by simp [mul_assoc]⟩
  · rintro ⟨s, a, hs, ha, hw⟩
    obtain ⟨t, ht, c, hc⟩ := h a ha
    have hc' : (t : K) * a = c * g := congrArg Subtype.val hc
    have h1 := dNeZero hs
    have h2 := dNeZero ht
    refine ⟨c * (s : K)⁻¹ * (t : K)⁻¹, (detLog q).mul_mem ((detLog q).mul_mem (aMemLocalRing q c.2)
      (localRingMembership hs)) (localRingMembership ht), ?_⟩
    rw [← hw] at hc'
    simp only [Matrix.cons_val_fin_one]
    field_simp
    linear_combination hc'

theorem spanIdentity_27 (Δ : ModelCountSizeEqnData X) [Unique (Fin Δ.count)] [Unique (Fin Δ.size)]
    [IsPrincipalIdealRing (X.chartImpl b)] (e : X.chartImpl b) (he : Squarefree e) (hΔ : ∀ j l, kerEqIdeal Δ b j l = e)
    (q : PrimeSpectrum (X.chartImpl b)) : ∃ (z : Fin 1 → K) (ι : _), ValuationCondition_15 Δ b q z ι := by
  obtain ⟨P, hP⟩ := (IsPrincipalIdealRing.principal q.asIdeal).principal
  have hmem : ∀ a, a ∈ q.asIdeal ↔ ∃ c, c * P = a := fun a => by rw [hP]; exact Ideal.mem_span_singleton'
  have h1 : (1 : X.chartImpl b) ∉ q.asIdeal := fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  by_cases hq : e ∈ q.asIdeal
  · obtain ⟨h, hh⟩ := (hmem e).1 hq
    have hActEqBy : h ∉ q.asIdeal := fun hn => by
      obtain ⟨c, hc⟩ := (hmem h).1 hn
      have hu : IsUnit P := he P ⟨c, by rw [← hh, ← hc]; ring⟩
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ((hmem P).2 ⟨1, one_mul _⟩) hu)
    refine ⟨![(e : K)], fun _ => some 0, localRingIdentity_8 q e hq fun a ha => ?_,
      fun j j' _ _ _ => Subsingleton.elim j j', fun j => ?_⟩
    · obtain ⟨c, hc⟩ := (hmem a).1 ha
      exact ⟨h, hActEqBy, c, by rw [← hh, ← hc]; ring⟩
    · ext w
      simp [defaultIff, hΔ]
  · refine ⟨![(P : K)], fun _ => none, localRingIdentity_8 q P ((hmem P).2 ⟨1, one_mul _⟩) fun a ha => ?_,
      fun j j' _ h _ => by simp at h, fun j => ?_⟩
    · obtain ⟨c, hc⟩ := (hmem a).1 ha
      exact ⟨1, h1, c, by rw [hc, one_mul]⟩
    · ext w
      rw [defaultIff, defaultIff, hΔ]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c * e, (detLog q).mul_mem hc (aMemLocalRing q e.2), by simp⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c * (e : K)⁻¹, (detLog q).mul_mem hc (localRingMembership hq), by simp [dNeZero hq]⟩

theorem algebraMapEqAeval {A : Subalgebra L K} {s : K} (hs : Transcendental L s) (hA : A = Algebra.adjoin L {s}) :
    ∃ φ : Polynomial L ≃ₐ[L] A, ∀ P, (φ P : K) = Polynomial.aeval s P := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hA
  subst hA
  exact ⟨AlgEquiv.ofInjective _ (transcendental_iff_injective.1 hs), fun _ => rfl⟩

theorem adjoinIdentity_18 (s : K) (v : Fin 2 → K) (h : ∀ i, v i = 1 ∨ v i = s) (hs : ∃ i, v i = s) :
    Algebra.adjoin L (Set.range v) = Algebra.adjoin L {s} := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono (Set.singleton_subset_iff.2 hs))
  rintro _ ⟨i, rfl⟩
  rcases h i with h | h <;> rw [h]
  exacts [one_mem _, Algebra.subset_adjoin rfl]

def powEqDet : ModelCountSizeEqnData aevalNeIdeal :=
  ⟨1, 1, fun _ _ => mvPolynomialInProof_302, fun _ => 6, 2, fun _ => 1, two_pos, countSize_2.homogeneous, countSize_2.proper⟩

theorem transcendentalEqAdjoin (b : Fin 2) : ∃ (s : RatFunc ℚ) (ε : ℚ), Transcendental ℚ s ∧ aevalNeIdeal.chartImpl b = Algebra.adjoin ℚ {s} ∧
    ε ≠ 0 ∧ ∀ j l, kerEqIdeal powEqDet b j l = Polynomial.aeval s (Polynomial.C ε * (Polynomial.X ^ 6 - Polynomial.C 1)) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have he : ∀ j l, kerEqIdeal powEqDet b j l = ratFunc_46 / (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) b ^ 6 := fun j l => by
    rw [← aevalEqRatFunc]; rfl
  have hc : aevalNeIdeal.chartImpl b = Algebra.adjoin ℚ (Set.range fun i : Fin 2 =>
    (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) i / (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) b) := rfl
  rw [hc]
  simp only [he]
  fin_cases b
  · refine ⟨RatFunc.X, 1, RatFunc.transcendental_X, adjoinIdentity_18 _ _ (fun i => ?_) ⟨1, by simp⟩, one_ne_zero,
      fun _ _ => by simp [ratFunc_46]⟩
    fin_cases i <;> simp
  · refine ⟨RatFunc.X⁻¹, -1, fun h => RatFunc.transcendental_X (K := ℚ) (IsAlgebraic.inv_iff.1 h),
      adjoinIdentity_18 _ _ (fun i => ?_) ⟨0, by simp⟩, by norm_num, fun _ _ => ?_⟩
    · fin_cases i <;> simp [hX]
    · simp [ratFunc_46]
      field_simp

theorem oneLeTwoAlgebraicIndependent : HasTrdegWeightCondition powEqDet 1 := by
  refine ⟨⟨algebraMapIdentity, ?_⟩, fun b => ?_, fun _ => one_le_two, fun b q _ => ?_⟩
  · have hind : AlgebraicIndependent ℚ algebraMapIdentity :=
      algebraicIndependent_unique_type_iff.2 (RatFunc.transcendental_X (K := ℚ))
    have hr : Set.range algebraMapIdentity = {RatFunc.X} := Set.range_const
    rw [hind.isTranscendenceBasis_iff_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top, hr,
      RatFunc.adjoin_X]
    infer_instance
  · obtain ⟨s, ε, hs, hA, -⟩ := transcendentalEqAdjoin b
    obtain ⟨φ, -⟩ := algebraMapEqAeval hs hA
    have : Algebra.Smooth ℚ (Polynomial ℚ) := ⟨inferInstance, inferInstance⟩
    exact Algebra.Smooth.of_equiv φ
  · obtain ⟨s, ε, hs, hA, hε, he⟩ := transcendentalEqAdjoin b
    obtain ⟨φ, hφ⟩ := algebraMapEqAeval hs hA
    have : IsPrincipalIdealRing (aevalNeIdeal.chartImpl b) := IsPrincipalIdealRing.of_surjective φ φ.surjective
    let _ : Unique (Fin powEqDet.count) := inferInstanceAs (Unique (Fin 1))
    let _ : Unique (Fin powEqDet.size) := inferInstanceAs (Unique (Fin 1))
    refine spanIdentity_27 powEqDet (φ (Polynomial.C ε * (Polynomial.X ^ 6 - Polynomial.C 1))) ?_
      (fun j l => by rw [he, hφ]) q
    have hsq : Squarefree (Polynomial.C ε * (Polynomial.X ^ 6 - Polynomial.C (1 : ℚ))) :=
      (associated_unit_mul_left _ _ (Polynomial.isUnit_C.2 hε.isUnit)).squarefree_iff.2
        (Polynomial.separable_X_pow_sub_C 1 (by norm_num) one_ne_zero).squarefree
    intro a ⟨c, hc⟩
    have := hsq (φ.symm a) ⟨φ.symm c, by rw [← map_mul, ← map_mul, ← hc, φ.symm_apply_apply]⟩
    simpa using this.map φ

end Arithmetic.GeneralTypeModels.SquarefreeIffAssociatedUnitMulLeftTheory

namespace Arithmetic.GeneralTypeModels

theorem ratFuncCoeff : ArithmeticCondition_569 := by
  intro h h₂
  obtain ⟨h₁, -⟩ := h ℚ (RatFunc ℚ) aevalNeIdeal SquarefreeIffAssociatedUnitMulLeftTheory.powEqDet 1 SquarefreeIffAssociatedUnitMulLeftTheory.oneLeTwoAlgebraicIndependent
  refine ⟨RatFunc ℚ, inferInstance, priorityRatFunc, aevalNeIdeal, SquarefreeIffAssociatedUnitMulLeftTheory.powEqDet, rfl, fun _ => rfl, SquarefreeIffAssociatedUnitMulLeftTheory.oneLeTwoAlgebraicIndependent,
    fun hs => h₁.1 hs ⟨1, 2, algebraMapIdentity, coeff, (h₂ _ _ _ _ 1 1 2 algebraMapIdentity coeff SquarefreeIffAssociatedUnitMulLeftTheory.oneLeTwoAlgebraicIndependent).2 countSizeCoeff_2⟩,
    fun G e _ hG => ?_⟩
  have h0 : restrictImpl G = 0 := Polynomial.funext fun t => by
    have := hG (![1, t] : Fin 2 → ℚ) (oneNeZeroAevalPolynomialMap t)
    simpa using (aevalPolynomial_2 G t).symm.trans this
  exact (aevalPolynomial_2 G RatFunc.X).trans (by rw [h0, map_zero])

end Arithmetic.GeneralTypeModels
