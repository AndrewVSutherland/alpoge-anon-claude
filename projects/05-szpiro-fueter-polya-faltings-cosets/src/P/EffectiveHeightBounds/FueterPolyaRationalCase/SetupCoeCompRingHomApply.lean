module
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues
open Polynomial IntermediateField

namespace LiftBoundConditionCondition

def SetupCondition {K : Type*} [Field K] (S T : Subring K) (z : K) : Prop := ∃ b ∈ S, b ≠ 0 ∧ b * z ∈ T

section SetupCondition
variable {K : Type*} [Field K] {S T : Subring K}

theorem SetupCondition.totalDegreeEqC {z : K} (h : z ∈ T) : SetupCondition S T z :=
  ⟨1, S.one_mem, one_ne_zero, by simpa using h⟩

theorem SetupCondition.mono {S' T' : Subring K} (hS : S ≤ S') (hT : T ≤ T') {z : K} (h : SetupCondition S T z) :
    SetupCondition S' T' z := by
  obtain ⟨b, hb, hb0Impl, hbz⟩ := h
  exact ⟨b, hS hb, hb0Impl, hT hbz⟩

theorem SetupCondition.add (hST : S ≤ T) {z w : K} (hz : SetupCondition S T z) (hw : SetupCondition S T w) :
    SetupCondition S T (z + w) := by
  obtain ⟨b, hb, hb0Impl, hbz⟩ := hz
  obtain ⟨c, hc, hc0, algebraMapInProof_149⟩ := hw
  refine ⟨b * c, S.mul_mem hb hc, mul_ne_zero hb0Impl hc0, ?_⟩
  have e : b * c * (z + w) = c * (b * z) + b * (c * w) := by ring
  rw [e]
  exact T.add_mem (T.mul_mem (hST hc) hbz) (T.mul_mem (hST hb) algebraMapInProof_149)

theorem SetupCondition.mul {z w : K} (hz : SetupCondition S T z) (hw : SetupCondition S T w) :
    SetupCondition S T (z * w) := by
  obtain ⟨b, hb, hb0Impl, hbz⟩ := hz
  obtain ⟨c, hc, hc0, algebraMapInProof_149⟩ := hw
  refine ⟨b * c, S.mul_mem hb hc, mul_ne_zero hb0Impl hc0, ?_⟩
  have e : b * c * (z * w) = (b * z) * (c * w) := by ring
  rw [e]
  exact T.mul_mem hbz algebraMapInProof_149

theorem SetupCondition.fderivIdentity {z : K} (hz : SetupCondition S S z) : SetupCondition S S z⁻¹ := by
  obtain ⟨b, hb, hb0Impl, hbz⟩ := hz
  rcases eq_or_ne z 0 with rfl | h0
  · exact SetupCondition.totalDegreeEqC (by simp)
  · refine ⟨b * z, hbz, mul_ne_zero hb0Impl h0, ?_⟩
    rwa [mul_assoc, mul_inv_cancel₀ h0, mul_one]

theorem SetupCondition.cMemAdjoin (hST : S ≤ T) {ι : Type*} (s : Finset ι) (g : ι → K)
    (h : ∀ i ∈ s, SetupCondition S T (g i)) : ∃ b ∈ S, b ≠ 0 ∧ ∀ i ∈ s, b * g i ∈ T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, S.one_mem, one_ne_zero, by simp⟩
  | insert j s hj ih =>
    obtain ⟨b, hb, hb0Impl, hbs⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨c, hc, hc0, hcj⟩ := h j (Finset.mem_insert_self j s)
    refine ⟨c * b, S.mul_mem hc hb, mul_ne_zero hc0 hb0Impl, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [mul_comm c b, mul_assoc]
      exact T.mul_mem (hST hb) hcj
    · rw [mul_assoc]
      exact T.mul_mem (hST hc) (hbs i hi)

end SetupCondition

section Indep
variable {f : BinaryPolynomialImpl}

theorem aEqZero_46 (hd : 1 ≤ f.natDegree) {a : BinaryPolynomialImpl} (h : a.comp f = 0) : a = 0 := by
  rcases comp_eq_zero_iff.1 h with h | ⟨-, h⟩
  · exact h
  · have := congrArg natDegree h
    rw [natDegree_C] at this
    omega

theorem valueEqZero_944 (hf : f.Monic) (hd : 1 ≤ f.natDegree) (a : Fin f.natDegree → BinaryPolynomialImpl)
    (h : ∑ j, (a j).comp f * X ^ (j : ℕ) = 0) : ∀ j, a j = 0 := by
  classical
  by_contra hNeInProof
  push Not at hNeInProof
  have hs : (Finset.univ.filter (fun j => a j ≠ 0)).Nonempty := by
    obtain ⟨j, hj⟩ := hNeInProof
    exact ⟨j, by simp [hj]⟩
  obtain ⟨j0Impl, hj0, hmax⟩ := (Finset.univ.filter (fun j => a j ≠ 0)).exists_max_image
    (fun j => (a j).natDegree * f.natDegree + j) hs
  have hToNatEqToNatOfNonneg : a j0Impl ≠ 0 := (Finset.mem_filter.1 hj0).2
  have hdegImpl : ∀ j, a j ≠ 0 →
      ((a j).comp f * X ^ (j : ℕ)).natDegree = (a j).natDegree * f.natDegree + j := by
    intro j hj
    have hc : (a j).comp f ≠ 0 := fun h' => hj (aEqZero_46 hd h')
    rw [natDegree_mul_X_pow _ hc, natDegree_comp]
  have hmodImpl : ∀ (n : ℕ) (j : Fin f.natDegree), (n * f.natDegree + j) % f.natDegree = j := by
    intro n j
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have key := congrArg (fun p => p.coeff ((a j0Impl).natDegree * f.natDegree + j0Impl)) h
  simp only [finsetSum_coeff, coeff_zero] at key
  rw [Finset.sum_eq_single j0Impl] at key
  · rw [coeff_mul_X_pow, ← natDegree_comp] at key
    have hlc : ((a j0Impl).comp f).leadingCoeff = (a j0Impl).leadingCoeff := by
      rw [leadingCoeff_comp (by omega), hf.leadingCoeff, one_pow, mul_one]
    have h0 : (a j0Impl).leadingCoeff = 0 := by rw [← hlc]; exact key
    exact hToNatEqToNatOfNonneg (leadingCoeff_eq_zero.1 h0)
  · intro j _ hj
    by_cases haj : a j = 0
    · simp [haj]
    · apply coeff_eq_zero_of_natDegree_lt
      rw [hdegImpl j haj]
      have h1 := hmax j (by simp [haj])
      have h2 : (a j).natDegree * f.natDegree + j ≠ (a j0Impl).natDegree * f.natDegree + j0Impl := by
        intro heq
        apply hj
        ext
        have := congrArg (· % f.natDegree) heq
        simp only [hmodImpl] at this
        exact this
      omega
  · simp

end Indep

section Setup
variable (f : BinaryPolynomialImpl)

def subringInProof_297 : Subring E := ((algebraMap BinaryPolynomialImpl E).comp ((compRingHom f).comp (mapRingHom C))).range

def subringInProof_400 : Subring E := ((algebraMap BinaryPolynomialImpl E).comp (compRingHom f)).range

def subringInProof_306 : Subring E := (algebraMap BinaryPolynomialImpl E).range

theorem subringBound_19 : subringInProof_297 f ≤ subringInProof_400 f := by
  rintro _ ⟨r, rfl⟩
  exact ⟨r.map C, rfl⟩

theorem subringBound_25 : subringInProof_400 f ≤ subringInProof_306 := by
  rintro _ ⟨r, rfl⟩
  exact ⟨r.comp f, rfl⟩

theorem subringBound_17 : subringInProof_297 f ≤ subringInProof_306 :=
  (subringBound_19 f).trans (subringBound_25 f)

theorem algebraMapIdentity_447 (q : ℚ) : algebraMap BinaryPolynomialImpl E (C (C q)) = algebraMap ℚ E q := by
  exact RingHom.congr_fun (RingHom.ext_rat ((algebraMap BinaryPolynomialImpl E).comp ((C : ℚ[X] →+* BinaryPolynomialImpl).comp C))
    (algebraMap ℚ E)) q

theorem zMembership_15 {z : E} (hz : z ∈ subringInProof_297 f) : z ∈ ℚ⟮ι f⟯ := by
  obtain ⟨r, rfl⟩ := hz
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n q =>
    simp only [RingHom.comp_apply, coe_mapRingHom, map_monomial, coe_compRingHom, monomial_comp,
      map_mul, map_pow]
    refine mul_mem ?_ (pow_mem (mem_adjoin_simple_self ℚ (ι f)) n)
    rw [algebraMapIdentity_447]
    exact IntermediateField.algebraMap_mem _ q

theorem subringInProof_380 {z : E} (hz : z ∈ ℚ⟮ι f⟯) : SetupCondition (subringInProof_297 f) (subringInProof_297 f) z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem w hw =>
    rw [Set.mem_singleton_iff.1 hw]
    exact SetupCondition.totalDegreeEqC ⟨X, by simp [ι]⟩
  | algebraMap q => exact SetupCondition.totalDegreeEqC ⟨C q, by simp [algebraMapIdentity_447]⟩
  | add _ _ _ _ h1 h2 => exact h1.add le_rfl h2
  | inv _ _ h => exact h.fderivIdentity
  | mul _ _ _ _ h1 h2 => exact h1.mul h2

theorem subringInProof_395 {z : E} (hz : z ∈ IntermediateField.adjoin (ℚ⟮ι f⟯) {ι (C X)}) :
    SetupCondition (subringInProof_400 f) (subringInProof_400 f) z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem w hw =>
    rw [Set.mem_singleton_iff.1 hw]
    exact SetupCondition.totalDegreeEqC ⟨C X, by simp [ι]⟩
  | algebraMap q =>
    exact (subringInProof_380 f q.2).mono (subringBound_19 f) (subringBound_19 f)
  | add _ _ _ _ h1 h2 => exact h1.add le_rfl h2
  | inv _ _ h => exact h.fderivIdentity
  | mul _ _ _ _ h1 h2 => exact h1.mul h2

theorem subringInProof_233 {z : E} (hz : z ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X}) :
    SetupCondition (subringInProof_297 f) subringInProof_306 z := by
  induction hz using Algebra.adjoin_induction with
  | mem w hw =>
    rcases hw with rfl | rfl
    · exact SetupCondition.totalDegreeEqC ⟨C X, rfl⟩
    · exact SetupCondition.totalDegreeEqC ⟨X, rfl⟩
  | algebraMap q => exact (subringInProof_380 f q.2).mono le_rfl (subringBound_17 f)
  | add _ _ _ _ h1 h2 => exact h1.add (subringBound_17 f) h2
  | mul _ _ _ _ h1 h2 => exact h1.mul h2

theorem algebraMapMemAdjoin_2 (h : ℚ[X]) : algebraMap BinaryPolynomialImpl E (C h) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)} := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n q =>
    have hx : algebraMap BinaryPolynomialImpl E (C X) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)} :=
      Algebra.subset_adjoin (Set.mem_singleton _)
    rw [← C_mul_X_pow_eq_monomial, C_mul, C_pow, map_mul, map_pow]
    refine mul_mem ?_ (pow_mem hx n)
    have hq : algebraMap ℚ E q ∈ ℚ⟮ι f⟯ := IntermediateField.algebraMap_mem _ q
    have := Subalgebra.algebraMap_mem (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) (⟨_, hq⟩ : ℚ⟮ι f⟯)
    rw [IntermediateField.algebraMap_apply] at this
    rw [algebraMapIdentity_447]
    exact this

end Setup

section Main
variable {f : BinaryPolynomialImpl}

theorem evalIdentity_239 (a : BinaryPolynomialImpl) : a.eval₂ ((algebraMap BinaryPolynomialImpl E).comp C) (ι X) = ι a := by
  rw [ι, ι, ← hom_eval₂, eval₂_C_X]

theorem monicEqNatDegree_13 {B : Type*} [CommRing B] [Nontrivial B] (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    (ψ : ℚ[X] →+* B) (τ : B) :
    (f.map ψ - C τ).Monic ∧ (f.map ψ - C τ).natDegree = f.natDegree := by
  refine ⟨(hf.map ψ).sub_of_left ?_, by rw [natDegree_sub_C, hf.natDegree_map]⟩
  refine degree_C_le.trans_lt ?_
  rw [degree_eq_natDegree (hf.map ψ).ne_zero, hf.natDegree_map]
  exact_mod_cast hd

theorem isIntegralAdjoin_29 (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) (ι X) := by
  let A := Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}
  let ψ : ℚ[X] →+* A := ((algebraMap BinaryPolynomialImpl E).comp C).codRestrict A (fun h => algebraMapMemAdjoin_2 f h)
  have ht : ι f ∈ A := Subalgebra.algebraMap_mem A (⟨ι f, mem_adjoin_simple_self ℚ (ι f)⟩ : ℚ⟮ι f⟯)
  refine ⟨f.map ψ - C ⟨ι f, ht⟩, (monicEqNatDegree_13 hf hd ψ _).1, ?_⟩
  rw [eval₂_sub, eval₂_C, eval₂_map]
  have e : (algebraMap A E).comp ψ = (algebraMap BinaryPolynomialImpl E).comp C := RingHom.ext fun _ => rfl
  rw [e, evalIdentity_239, sub_eq_zero]
  rfl

theorem transcendentalField (hd : 1 ≤ f.natDegree) : Transcendental (ℚ⟮ι f⟯) (ι (C X)) := by
  classical
  rintro ⟨G, hG0Impl, hG⟩
  have hden : ∀ n ∈ Finset.range (G.natDegree + 1),
      SetupCondition (subringInProof_297 f) (subringInProof_297 f) (G.coeff n : E) :=
    fun n _ => subringInProof_380 f (G.coeff n).2
  obtain ⟨b, hb, hb0Impl, hbG⟩ := SetupCondition.cMemAdjoin le_rfl _ _ hden
  choose! r hr using fun n hn => RingHom.mem_range.1 (hbG n hn)
  let B : BinaryPolynomialImpl := ∑ n ∈ Finset.range (G.natDegree + 1), (r n).map C * C (X ^ n)
  have hB : algebraMap BinaryPolynomialImpl E (B.comp f) = 0 := by
    have e1 : b * aeval (ι (C X)) G = 0 := by rw [hG, mul_zero]
    rw [aeval_eq_sum_range, Finset.mul_sum] at e1
    rw [← e1, ← coe_compRingHom_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [coe_compRingHom_apply, mul_comp, C_comp, map_mul, Algebra.smul_def, ← mul_assoc]
    congr 1
    · exact hr n hn
    · rw [C_pow, map_pow]
      rfl
  have hB0 : B = 0 := aEqZero_46 hd ((map_eq_zero_iff _ (IsFractionRing.injective BinaryPolynomialImpl E)).1 hB)
  apply hG0Impl
  refine Polynomial.ext fun n => ?_
  rw [coeff_zero]
  by_cases hn : n ∈ Finset.range (G.natDegree + 1)
  · have hr0 : r n = 0 := by
      ext m
      have := congrArg (fun p : BinaryPolynomialImpl => (p.coeff m).coeff n) hB0
      simp only [B, finsetSum_coeff, coeff_mul_C, coeff_map, coeff_zero] at this
      simpa [coeff_C_mul, coeff_X_pow, hn] using this
    have := hr n hn
    rw [hr0, map_zero, eq_comm, mul_eq_zero] at this
    exact_mod_cast this.resolve_left hb0Impl
  · exact coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hn)

end Main

section UniformEffectiveAlgebra
variable {f : BinaryPolynomialImpl}

abbrev intermediateFieldInProof_80 (f : BinaryPolynomialImpl) : IntermediateField (ℚ⟮ι f⟯) E :=
  IntermediateField.adjoin (ℚ⟮ι f⟯) {ι (C X)}

def intermediateFieldInProof_98 (f : BinaryPolynomialImpl) : ℚ[X] →+* intermediateFieldInProof_80 f := ((algebraMap BinaryPolynomialImpl E).comp C).codRestrict (intermediateFieldInProof_80 f)
  (fun h => IntermediateField.algebra_adjoin_le_adjoin _ _ (algebraMapMemAdjoin_2 f h))

theorem intermediateFieldMembership_18 : ι f ∈ intermediateFieldInProof_80 f :=
  (intermediateFieldInProof_80 f).algebraMap_mem ⟨ι f, mem_adjoin_simple_self ℚ (ι f)⟩

def polynomialInProof_25 (f : BinaryPolynomialImpl) : (intermediateFieldInProof_80 f)[X] := f.map (intermediateFieldInProof_98 f) - C ⟨ι f, intermediateFieldMembership_18⟩

theorem aevalEqZero_169 : aeval (ι X) (polynomialInProof_25 f) = 0 := by
  rw [polynomialInProof_25, map_sub, aeval_C, aeval_def, eval₂_map]
  have e : (algebraMap (intermediateFieldInProof_80 f) E).comp (intermediateFieldInProof_98 f) = (algebraMap BinaryPolynomialImpl E).comp C :=
    RingHom.ext fun _ => rfl
  rw [e, evalIdentity_239, sub_eq_zero]
  rfl

theorem isIntegralIntermediateField_2 (hf : f.Monic) (hd : 1 ≤ f.natDegree) : IsIntegral (intermediateFieldInProof_80 f) (ι X) :=
  ⟨polynomialInProof_25 f, (monicEqNatDegree_13 hf hd _ _).1, aevalEqZero_169⟩

theorem minpolyEqAeval (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    minpoly (intermediateFieldInProof_80 f) (ι X) = polynomialInProof_25 f := by
  classical
  obtain ⟨hm, hdegImpl⟩ := monicEqNatDegree_13 hf hd (intermediateFieldInProof_98 f) ⟨ι f, intermediateFieldMembership_18⟩
  have hint := isIntegralIntermediateField_2 hf hd
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hm
    (minpoly.dvd _ _ aevalEqZero_169) ?_).symm
  rw [hdegImpl]
  by_contra hlt
  push Not at hlt
  set m := minpoly (intermediateFieldInProof_80 f) (ι X) with hMulEqUnits
  have hden : ∀ j ∈ Finset.range f.natDegree,
      SetupCondition (subringInProof_400 f) (subringInProof_400 f) (m.coeff j : E) :=
    fun j _ => subringInProof_395 f (m.coeff j).2
  obtain ⟨b, hb, hb0Impl, hbmImpl⟩ := SetupCondition.cMemAdjoin le_rfl _ _ hden
  choose! a ha using fun j hj => RingHom.mem_range.1 (hbmImpl j hj)
  have hsum : ∑ j : Fin f.natDegree, (a j).comp f * X ^ (j : ℕ) = 0 := by
    apply IsFractionRing.injective BinaryPolynomialImpl E
    rw [map_zero, map_sum]
    have e1 : b * aeval (ι X) m = 0 := by rw [hMulEqUnits, minpoly.aeval, mul_zero]
    rw [aeval_eq_sum_range' hlt, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range] at e1
    rw [← e1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, Algebra.smul_def, ← mul_assoc]
    congr 1
    exact ha j (Finset.mem_range.2 j.isLt)
  have h0 := valueEqZero_944 hf hd (fun j => a j) hsum ⟨m.natDegree, hlt⟩
  have := ha m.natDegree (Finset.mem_range.2 hlt)
  simp only [h0, map_zero] at this
  rw [coeff_natDegree, (minpoly.monic hint).leadingCoeff] at this
  simp only [OneMemClass.coe_one, mul_one] at this
  exact hb0Impl this.symm

theorem adjoinEqTop_26 (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    Algebra.adjoin (intermediateFieldInProof_80 f) {ι X} = ⊤ := by
  have hmem : ∀ a : BinaryPolynomialImpl, algebraMap BinaryPolynomialImpl E a ∈ IntermediateField.adjoin (intermediateFieldInProof_80 f) {ι X} := by
    intro a
    apply IntermediateField.algebra_adjoin_le_adjoin
    have e : aeval (ι X) (a.map (intermediateFieldInProof_98 f)) = algebraMap BinaryPolynomialImpl E a := by
      rw [aeval_def, eval₂_map]
      exact evalIdentity_239 a
    rw [← e]
    exact aeval_mem_adjoin_singleton _ _
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (isIntegralIntermediateField_2 hf hd).isAlgebraic, eq_top_iff]
  intro z _
  rw [IntermediateField.mem_toSubalgebra]
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := BinaryPolynomialImpl) z
  exact div_mem (hmem a) (hmem b)

def powerBasisIntermediateField (hf : f.Monic) (hd : 1 ≤ f.natDegree) : PowerBasis (intermediateFieldInProof_80 f) E :=
  (Algebra.adjoin.powerBasis (isIntegralIntermediateField_2 hf hd)).map
    ((Subalgebra.equivOfEq _ _ (adjoinEqTop_26 hf hd)).trans Subalgebra.topEquiv)

theorem genIdentity_25 (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    (powerBasisIntermediateField hf hd).gen = ι X := by
  simp [powerBasisIntermediateField]

theorem finrankIdentity_3 (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    Module.finrank (intermediateFieldInProof_80 f) E = f.natDegree := by
  rw [(powerBasisIntermediateField hf hd).finrank, ← (powerBasisIntermediateField hf hd).natDegree_minpoly,
    genIdentity_25, minpolyEqAeval hf hd]
  exact (monicEqNatDegree_13 hf hd _ _).2

end UniformEffectiveAlgebra

end LiftBoundConditionCondition
end Arithmetic.Deduction.RationalValues
