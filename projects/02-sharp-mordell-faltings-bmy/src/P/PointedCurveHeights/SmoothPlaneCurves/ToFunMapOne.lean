import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech
import P.PointedCurveHeights.SmoothPlaneCurves.RangeEqGenus
import P.PointedCurveHeights.SmoothPlaneCurves.QEqZero
import P.PointedCurveHeights.SmoothPlaneCurves.AIdentity
import P.PointedCurveHeights.SmoothPlaneCurves.IsIdempotentElemEqIdeal

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.DegreesDefDomainTheory

open Arithmetic.MilnorWood.PlaneCurves

variable {R : Type} [CommRing R]

def supportFilter_2 (F : SubfieldWittVectorCondition R) (i k : ℕ) : R :=
  ∑ m ∈ F.support.filter (fun m => m 0 = i ∧ m 2 = k), F.coeff m

lemma supportFilterIdentity_5 {R' : Type} [CommRing R'] (φ : R →+* R') (F : SubfieldWittVectorCondition R) (i k : ℕ) :
    supportFilter_2 (map φ F) i k = φ (supportFilter_2 F i k) := by
  unfold supportFilter_2
  rw [map_sum]
  have hsub : (map φ F).support.filter (fun m => m 0 = i ∧ m 2 = k) ⊆
      F.support.filter (fun m => m 0 = i ∧ m 2 = k) :=
    Finset.filter_subset_filter _ (support_map_subset φ F)
  rw [Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun m _ => coeff_map φ F m
  · intro m isHomogeneousGt hm
    by_contra h
    exact hm (Finset.mem_filter.mpr ⟨mem_support_iff.mpr h, (Finset.mem_filter.mp isHomogeneousGt).2⟩)

def mvPolynomialLeCard (δ : ℕ) : Fin (genusImpl δ) ≃ ((Finset.range δ).sigma fun k => Finset.Ioo 0 k) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, StepProofs.SubmoduleFieldSubmoduleOfCarrier.CardIooChooseSuccSuccTheory.rangeEqGenus])).symm



def subfieldInProof_52 (D : ℕ) (m : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (m 0) + Finsupp.single 1 (D - m 0 - m 2) + Finsupp.single 2 (m 2)

lemma subfieldIdentity_41 (D : ℕ) (m : Fin 3 →₀ ℕ) :
    subfieldInProof_52 D m 0 = m 0 ∧ subfieldInProof_52 D m 1 = D - m 0 - m 2 ∧ subfieldInProof_52 D m 2 = m 2 := by
  simp [subfieldInProof_52]

def aevalIdentity_19 (D : ℕ) (F : SubfieldWittVectorCondition R) : SubfieldWittVectorCondition R :=
  ∑ m ∈ F.support, monomial (subfieldInProof_52 D m) (F.coeff m)

lemma subfieldEqD {D : ℕ} {m : Fin 3 →₀ ℕ} (h : m 0 + m 2 ≤ D) : (subfieldInProof_52 D m).degree = D := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  obtain ⟨h0, h1, h2⟩ := subfieldIdentity_41 D m
  rw [h0, h1, h2]
  omega

lemma addLeTotalDegree {F : SubfieldWittVectorCondition R} {m : Fin 3 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 2 ≤ F.totalDegree := by
  have := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
  omega

lemma aevalIdentityIsHomogeneous {F : SubfieldWittVectorCondition R} {D : ℕ} (hD : F.totalDegree ≤ D) :
    (aevalIdentity_19 D F).IsHomogeneous D := by
  apply IsHomogeneous.sum
  intro m hm
  apply isHomogeneous_monomial
  exact subfieldEqD ((addLeTotalDegree hm).trans hD)

lemma aevalIdentity_38 {X : Fin 3 → R⸨X⸩} (h1 : X 1 = 1) (D : ℕ) (F : SubfieldWittVectorCondition R) :
    aeval X (aevalIdentity_19 D F) = aeval X F := by
  conv_rhs => rw [F.as_sum]
  simp only [aevalIdentity_19, map_sum, aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_three]
  refine Finset.sum_congr rfl fun m _ => ?_
  obtain ⟨h0, h1Impl, h2⟩ := subfieldIdentity_41 D m
  rw [h0, h1Impl, h2, h1]
  simp

lemma subfieldIff_7 (D : ℕ) (m t : Fin 3 →₀ ℕ) : subfieldInProof_52 D m = subfieldInProof_52 D t ↔ m 0 = t 0 ∧ m 2 = t 2 := by
  constructor
  · intro h
    exact ⟨by simpa [(subfieldIdentity_41 D m).1, (subfieldIdentity_41 D t).1] using congrArg (· 0) h,
      by simpa [(subfieldIdentity_41 D m).2.2, (subfieldIdentity_41 D t).2.2] using congrArg (· 2) h⟩
  · rintro ⟨h0, h2⟩
    simp only [subfieldInProof_52, h0, h2]

lemma degreeOfStrictBound_3 {F : SubfieldWittVectorCondition R} {δ D : ℕ} (hF : degreeOf 2 F < δ) :
    degreeOf 2 (aevalIdentity_19 D F) < δ := by
  have hδ : 0 < δ := lt_of_le_of_lt (Nat.zero_le _) hF
  rw [degreeOf_lt_iff hδ] at hF ⊢
  intro b hb
  obtain ⟨m, hm, hb'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hb)
  rw [Finset.mem_singleton.mp (support_monomial_subset hb'), (subfieldIdentity_41 D m).2.2]
  exact hF m hm

lemma aevalIdentityEqSupportFilter (D : ℕ) (F : SubfieldWittVectorCondition R) (t : Fin 3 →₀ ℕ) :
    (aevalIdentity_19 D F).coeff (subfieldInProof_52 D t) = supportFilter_2 F (t 0) (t 2) := by
  simp only [aevalIdentity_19, coeff_sum, coeff_monomial, subfieldIff_7, supportFilter_2]
  rw [Finset.sum_filter]

lemma supportFilterEqZero {D' : Type} [CommRing D'] [IsDomain D'] (hK : FamCardCondition) {δ : ℕ} {G : SubfieldWittVectorCondition D'}
    {X : Fin 3 → D'⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) {F : SubfieldWittVectorCondition D'} (hF : degreeOf 2 F < δ)
    (h0 : aeval X F = 0) (i k : ℕ) : supportFilter_2 F i k = 0 := by
  set D := F.totalDegree + i + k
  have hH := aevalIdentityIsHomogeneous (F := F) (D := D) (by omega)
  have hz := StepProofs.SubmoduleFieldSubmoduleOfCarrier.DegreeOfMulEqDegreeOfTheory.qEqZero_2 hK hP hH (degreeOfStrictBound_3 hF)
    (by rw [aevalIdentity_38 hP.2.2.2.2.1, h0])
  have := aevalIdentityEqSupportFilter D F (Finsupp.single 0 i + Finsupp.single 2 k)
  rw [hz, AddMonoidAlgebra.coeff_zero] at this
  simpa using this.symm




def aevalInProof_35 {δ : ℕ} {G : SubfieldWittVectorCondition R} {X : Fin 3 → R⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) (M : ℕ) : SubfieldWittVectorCondition R :=
  if hM : 1 ≤ M then Classical.choose ((Classical.choose_spec (StepProofs.SubmoduleFieldSubmoduleOfCarrier.HasseDerivSingleCoeffCoePowerTheory.isIdempotentElemEqIdeal hP hM)).1 :
    ∃ F : SubfieldWittVectorCondition R, aeval X F = _) else 1

def aevalLeRfl {δ : ℕ} {G : SubfieldWittVectorCondition R} {X : Fin 3 → R⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) (M : ℕ) : SubfieldWittVectorCondition R :=
  if hδ : 0 < δ then Classical.choose (Classical.choose_spec (StepProofs.SubmoduleFieldSubmoduleOfCarrier.FinSuccEquivCoeffIsHomogeneousTheory.isHomogeneousEqAdd hδ hP.1
    hP.2.2.1 (aevalIdentityIsHomogeneous (F := aevalInProof_35 hP M) le_rfl))) else 0


lemma evalPderivMapGt (hB : IsHomogeneousEvalCondition_3) {δ : ℕ} {G : SubfieldWittVectorCondition R} {X : Fin 3 → R⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X)
    {R' : Type} [CommRing R'] (φ : R →+* R') :
    IsHomogeneousIsSmoothFormCondition_2 δ (map φ G) (fun i => (X i).map φ) := by
  obtain ⟨hG, hS, h1, hClosedBallMembership, hX1, ρ, hρ⟩ := hP
  refine ⟨hG.map φ, ?_, ?_, ?_, ?_, ρ.map φ, ?_⟩
  · intro L _ ψ x hx hd
    apply hS L (ψ.comp φ) x
    · simpa [eval₂_map] using hx
    · intro i
      simpa [eval₂_map, pderiv_map] using hd i
  · simp [coeff_map, h1]
  · show (X 0).map φ = _
    rw [hClosedBallMembership]
    exact (HahnSeries.map_single (f := (φ : R →+* R').toMonoidWithZeroHom.toZeroHom)).trans (by simp)
  · show (X 1).map φ = _
    rw [hX1]
    exact HahnSeries.map_one (φ : R →+* R').toMonoidWithZeroHom
  · have := (hB δ R G hG).2 _ _ _ hρ |>.2.1 R' φ
    convert this using 2
    funext i
    fin_cases i <;> simp


section Domain

variable {D : Type} [CommRing D] [IsDomain D]

def DegreeOfAevalCondition (δ : ℕ) (X : Fin 3 → D⸨X⸩) (E : ℕ → SubfieldWittVectorCondition D) : Prop := ∀ n, degreeOf 2 (E n) < δ ∧
  (∃ u ∈ (aeval X : SubfieldWittVectorCondition D →ₐ[D] D⸨X⸩).range, 1 - aeval X (E n) = X 2 ^ (n + 1) * u) ∧
  (∃ w ∈ (aeval X : SubfieldWittVectorCondition D →ₐ[D] D⸨X⸩).range, X 2 ^ (n + 1) * aeval X (E n) = X 0 ^ (n + 1) * w) ∧
  (∃ t ∈ (aeval X : SubfieldWittVectorCondition D →ₐ[D] D⸨X⸩).range, aeval X (E n) * X 2 = X 0 * t)

def genusInProof_4 {S : Type} [CommRing S] (δ : ℕ) (E : ℕ → SubfieldWittVectorCondition S) (n : ℕ) : Fin (genusImpl δ) → S :=
  fun ι => if (mvPolynomialLeCard δ ι).1.2 ≤ n + 1 then supportFilter_2 (E n) (n + 1 - (mvPolynomialLeCard δ ι).1.2) (mvPolynomialLeCard δ ι).1.1 else 0

end Domain

def toFunMapOne_6 {R' : Type} [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun x := x.map φ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (φ : R →ₙ+* R')
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

lemma arithmeticEq_34 {R' : Type} [CommRing R'] (φ : R →+* R') (x : R⸨X⸩) : toFunMapOne_6 φ x = x.map φ := rfl

lemma aevalIdentity_528 {R' : Type} [CommRing R'] (φ : R →+* R') (X : Fin 3 → R⸨X⸩) (F : SubfieldWittVectorCondition R) :
    aeval (fun i => (X i).map φ) (map φ F) = toFunMapOne_6 φ (aeval X F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [map_C, aeval_C]
    ext n
    rw [arithmeticEq_34]
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [HahnSeries.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul (map φ), map_X, map_mul, hp, aeval_X, map_mul (aeval X), aeval_X, map_mul]
    rfl

lemma aevalMembership_28 {R' : Type} [CommRing R'] (φ : R →+* R') {X : Fin 3 → R⸨X⸩} {u : R⸨X⸩}
    (hu : u ∈ (aeval X : SubfieldWittVectorCondition R →ₐ[R] R⸨X⸩).range) :
    toFunMapOne_6 φ u ∈ (aeval (fun i => (X i).map φ) : SubfieldWittVectorCondition R' →ₐ[R'] R'⸨X⸩).range := by
  obtain ⟨U, rfl⟩ := hu
  exact ⟨map φ U, aevalIdentity_528 φ X U⟩

lemma degreeOfBound_2 {R' : Type} [CommRing R'] (φ : R →+* R') (F : SubfieldWittVectorCondition R) :
    degreeOf 2 (map φ F) ≤ degreeOf 2 F := by
  rw [degreeOf_def, degreeOf_def]
  exact Multiset.count_le_of_le _ (by
    simp only [degrees_def]
    exact Finset.sup_mono (support_map_subset φ F))

lemma aevalIdentity_740 {δ : ℕ} {G : SubfieldWittVectorCondition R} {X : Fin 3 → R⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) {M : ℕ} (hM : 1 ≤ M) :
    (∃ u ∈ (aeval X : SubfieldWittVectorCondition R →ₐ[R] R⸨X⸩).range, 1 - aeval X (aevalInProof_35 hP M) = X 2 ^ M * u) ∧
    (∃ w ∈ (aeval X : SubfieldWittVectorCondition R →ₐ[R] R⸨X⸩).range, X 2 ^ M * aeval X (aevalInProof_35 hP M) = X 0 ^ M * w) ∧
    (∃ t ∈ (aeval X : SubfieldWittVectorCondition R →ₐ[R] R⸨X⸩).range, aeval X (aevalInProof_35 hP M) * X 2 = X 0 * t) := by
  have hspec := Classical.choose_spec (StepProofs.SubmoduleFieldSubmoduleOfCarrier.HasseDerivSingleCoeffCoePowerTheory.isIdempotentElemEqIdeal hP hM)
  have hvalImpl : aeval X (aevalInProof_35 hP M) = Classical.choose
      (StepProofs.SubmoduleFieldSubmoduleOfCarrier.HasseDerivSingleCoeffCoePowerTheory.isIdempotentElemEqIdeal hP hM) := by
    unfold aevalInProof_35
    rw [dif_pos hM]
    exact Classical.choose_spec (hspec.1 : ∃ F : SubfieldWittVectorCondition R, aeval X F = _)
  rw [hvalImpl]
  exact hspec.2

lemma degreeOfEqAdd {δ : ℕ} {G : SubfieldWittVectorCondition R} {X : Fin 3 → R⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) (hδ : 0 < δ) (M : ℕ) :
    degreeOf 2 (aevalLeRfl hP M) < δ ∧ ∃ Q, aevalIdentity_19 (aevalInProof_35 hP M).totalDegree (aevalInProof_35 hP M) =
      G * Q + aevalLeRfl hP M := by
  unfold aevalLeRfl
  rw [dif_pos hδ]
  have hspec := Classical.choose_spec (Classical.choose_spec (StepProofs.SubmoduleFieldSubmoduleOfCarrier.FinSuccEquivCoeffIsHomogeneousTheory.isHomogeneousEqAdd hδ hP.1
    hP.2.2.1 (aevalIdentityIsHomogeneous (F := aevalInProof_35 hP M) le_rfl)))
  exact ⟨hspec.2.1, _, hspec.2.2⟩

lemma degreeOfStrictBound_4 {δ : ℕ} {G : SubfieldWittVectorCondition R} {X : Fin 3 → R⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) (hδ : 0 < δ)
    (M : ℕ) : degreeOf 2 (aevalLeRfl hP M) < δ := (degreeOfEqAdd hP hδ M).1

lemma aevalIdentity_839 {δ : ℕ} {G : SubfieldWittVectorCondition R} {X : Fin 3 → R⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) (hδ : 0 < δ) (M : ℕ) :
    aeval X (aevalLeRfl hP M) = aeval X (aevalInProof_35 hP M) := by
  obtain ⟨Q, hQ⟩ := (degreeOfEqAdd hP hδ M).2
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  have := congrArg (aeval X) hQ
  rw [aevalIdentity_38 hP.2.2.2.2.1, map_add, map_mul, hρ.1, zero_mul, zero_add] at this
  exact this.symm

lemma addGt_66 (hB : IsHomogeneousEvalCondition_3) {δ : ℕ} {G : SubfieldWittVectorCondition R} {X : Fin 3 → R⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X)
    {R' : Type} [CommRing R'] [IsDomain R'] (φ : R →+* R') :
    DegreeOfAevalCondition δ (fun i => (X i).map φ) (fun n => map φ (aevalLeRfl hP (n + 1))) := by
  have hδ : 0 < δ := by
    by_contra hValueNonneg
    obtain rfl : δ = 0 := by omega
    have h10Impl : (1 : R) = 0 := by
      have hc : G.coeff 0 = 1 := by simpa using hP.2.2.1
      rcases eq_or_ne G 0 with hG0Impl | hG0Impl
      · simp [hG0Impl] at hc
        exact hc.symm
      · have ht := hP.1.totalDegree hG0Impl
        have conjInProof : G = C 1 := by
          rw [totalDegree_eq_zero_iff_eq_C] at ht
          rw [ht, hc]
        obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
        have h0 := hρ.1
        rw [conjInProof, aeval_C, map_one] at h0
        simpa using congrArg (fun x : R⸨X⸩ => x.coeff 0) h0
    have := φ.map_one
    rw [h10Impl, map_zero] at this
    exact zero_ne_one this
  intro n
  have hM : 1 ≤ n + 1 := by omega
  obtain ⟨hu, hw, ht⟩ := aevalIdentity_740 hP hM
  have hvalImpl : aeval (fun i => (X i).map φ) (map φ (aevalLeRfl hP (n + 1))) =
      toFunMapOne_6 φ (aeval X (aevalInProof_35 hP (n + 1))) := by
    rw [aevalIdentity_528, aevalIdentity_839 hP hδ]
  have hX : ∀ i, (X i).map φ = toFunMapOne_6 φ (X i) := fun i => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (degreeOfBound_2 φ _) (degreeOfStrictBound_4 hP hδ _)
  · obtain ⟨u, hu, he⟩ := hu
    refine ⟨toFunMapOne_6 φ u, aevalMembership_28 φ hu, ?_⟩
    beta_reduce
    rw [hvalImpl, hX, ← map_one (toFunMapOne_6 φ), ← map_sub, he, map_mul, map_pow]
  · obtain ⟨w, hw, he⟩ := hw
    refine ⟨toFunMapOne_6 φ w, aevalMembership_28 φ hw, ?_⟩
    beta_reduce
    rw [hvalImpl, hX, hX, ← map_pow, ← map_mul, he, map_mul, map_pow]
  · obtain ⟨t, ht, he⟩ := ht
    refine ⟨toFunMapOne_6 φ t, aevalMembership_28 φ ht, ?_⟩
    beta_reduce
    rw [hvalImpl, hX, hX, ← map_mul, he, map_mul]

lemma genusIdentity_2 {δ : ℕ} {G : SubfieldWittVectorCondition R} {X : Fin 3 → R⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X)
    {R' : Type} [CommRing R'] (φ : R →+* R') (n : ℕ) :
    genusInProof_4 δ (fun n => map φ (aevalLeRfl hP (n + 1))) n = φ ∘ genusInProof_4 δ (fun n => aevalLeRfl hP (n + 1)) n := by
  funext ι
  simp only [genusInProof_4, Function.comp_apply]
  split_ifs
  · exact supportFilterIdentity_5 φ _ _ _
  · exact (map_zero φ).symm

end Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.DegreesDefDomainTheory
