module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.GaussValuationResidues.ComapAlgebraMap

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces.ZModCarrier
open Dual IsLocalRing Polynomial ArithmeticAbelianHeightsCondition_18
open scoped NNReal

abbrev ResidueFieldValuationSubringCarrier (s : FieldPointAbsoluteValueStrictData) : Type := ResidueField s.v.valuationSubring

theorem isAlgClosedInProof_5 (s : FieldPointAbsoluteValueStrictData) : IsAlgClosed (ResidueFieldValuationSubringCarrier s) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨P, hPp, hPdeg, hSubringGtMvPolynomial⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ residue_surjective p)) hp
  have hinj : Function.Injective (algebraMap s.v.valuationSubring AlgebraicClosureCarrier) := Subtype.val_injective
  have hdegImpl : (P.map (algebraMap s.v.valuationSubring AlgebraicClosureCarrier)).degree ≠ 0 := by
    refine (Polynomial.natDegree_pos_iff_degree_pos.1 ?_).ne'
    rw [Polynomial.natDegree_map_eq_of_injective hinj, hPdeg]
    exact Irreducible.natDegree_pos hirr
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdegImpl
  have hint : IsIntegral s.v.valuationSubring r := ⟨P, hSubringGtMvPolynomial, by rw [← Polynomial.eval_map]; exact hr⟩
  obtain ⟨r', rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨residue _ r', ?_⟩
  have h0 : P.eval r' = 0 := by
    apply hinj
    rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map]
    exact hr
  rw [← hPp, Polynomial.eval_map, Polynomial.eval₂_hom, h0, map_zero]

theorem isSeparableInProof_6 {K Y : Type} [Field K] [Field Y] [Algebra K Y] (L : IntermediateField K Y)
    (p : Y[X]) (hp : ∀ i, p.coeff i ∈ L) {t : Y} (h0 : p.eval t = 0) (h1 : p.derivative.eval t ≠ 0) :
    IsSeparable L t := by
  obtain ⟨lieInProof_7, hmapImpl⟩ := (Polynomial.mem_lifts p).1
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap L Y) p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩)
  have hMinpolyDistinct_2 : lieInProof_7 ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hmapImpl
    rw [← hmapImpl] at h1
    simp at h1
  have hComapAlgebraMap : aeval t lieInProof_7 = 0 := by rw [aeval_def, ← eval_map, hmapImpl, h0]
  have hint : IsIntegral L t := (isAlgebraic_iff_isIntegral).1 ⟨lieInProof_7, hMinpolyDistinct_2, hComapAlgebraMap⟩
  obtain ⟨r, hr⟩ := minpoly.dvd L t hComapAlgebraMap
  have hm0 : ((minpoly L t).map (algebraMap L Y)).eval t = 0 := by
    rw [eval_map, ← aeval_def, minpoly.aeval]
  have hd : ((minpoly L t).map (algebraMap L Y)).derivative.eval t ≠ 0 := by
    intro h
    apply h1
    rw [← hmapImpl, hr, Polynomial.map_mul, Polynomial.derivative_mul, eval_add, eval_mul, eval_mul, h, hm0,
      zero_mul, zero_mul, add_zero]
  have hNeInProof : (minpoly L t).derivative ≠ 0 := by
    intro h
    apply hd
    rw [Polynomial.derivative_map, h, Polynomial.map_zero, eval_zero]
  exact (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 hNeInProof

section Valued
variable {X : Type} [Field X] [Algebra AlgebraicClosureCarrier X] (s : FieldPointAbsoluteValueStrictData) (v : Valuation X ℝ≥0)
  (hc : ∀ c, v (algebraMap AlgebraicClosureCarrier X c) = s.v c) {g : ℕ}

abbrev residueFieldValuationSubring_2 : Algebra (ResidueFieldValuationSubringCarrier s) (ResidueField v.valuationSubring) :=
  (ResidueField.map (valuationSubringInProof_18 s v hc)).toAlgebra

theorem isLocalRingEqEval (U : Fin g → X) (hU : ∀ i, v (U i) ≤ 1) (P : MvPolynomial (Fin g) s.v.valuationSubring)
    (h : v (MvPolynomial.aeval U (P.map s.v.valuationSubring.subtype)) ≤ 1) :
    letI := residueFieldValuationSubring_2 s v hc
    residue v.valuationSubring ⟨_, h⟩ = MvPolynomial.aeval (residueFieldValuationSubring v U hU) (P.map (residue _)) := by
  letI := residueFieldValuationSubring_2 s v hc
  have he : (⟨_, h⟩ : v.valuationSubring) =
      MvPolynomial.eval₂ (valuationSubringInProof_18 s v hc) (fun i => (⟨U i, hU i⟩ : v.valuationSubring)) P :=
    Subtype.ext (mvPolynomialIdentity_133 s v hc U hU P).symm
  rw [he, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  congr 1

theorem mvPolynomialEqOne_10 (U : Fin g → X) (hG : ContinuousOnPtsCondition s.v v U) (P : MvPolynomial (Fin g) s.v.valuationSubring)
    {d} (hd : s.v (P.coeff d : AlgebraicClosureCarrier) = 1) : v (MvPolynomial.aeval U (P.map s.v.valuationSubring.subtype)) = 1 := by
  rw [hG]
  refine le_antisymm (Finset.sup_le fun d' _ => ?_) (Finset.le_sup_of_le (b := d) ?_ ?_)
  · rw [MvPolynomial.coeff_map]; exact (P.coeff d').2
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    intro h0
    rw [show (P.coeff d : AlgebraicClosureCarrier) = s.v.valuationSubring.subtype (P.coeff d) from rfl, h0, map_zero] at hd
    exact zero_ne_one hd
  · rw [MvPolynomial.coeff_map]; exact hd.ge

theorem pEqValuationSubring (U : Fin g → X) (hG : ContinuousOnPtsCondition s.v v U) (P : MvPolynomial (Fin g) AlgebraicClosureCarrier)
    (h : v (MvPolynomial.aeval U P) ≤ 1) :
    ∃ P' : MvPolynomial (Fin g) s.v.valuationSubring, P = P'.map s.v.valuationSubring.subtype := by
  have hmem : P ∈ Set.range (MvPolynomial.map s.v.valuationSubring.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨d, hd, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 ha
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [hG] at h
    exact (Finset.le_sup (f := fun d => s.v (P.coeff d)) hd).trans h
  obtain ⟨P', hP'⟩ := hmem
  exact ⟨P', hP'.symm⟩

theorem letIInProof_20 (U : Fin g → X) (hU : ∀ i, v (U i) ≤ 1) (hG : ContinuousOnPtsCondition s.v v U) {y : X}
    (hy : y ∈ IntermediateField.adjoin AlgebraicClosureCarrier (Set.range U)) (hy1 : v y ≤ 1) :
    letI := residueFieldValuationSubring_2 s v hc
    residue v.valuationSubring ⟨y, hy1⟩ ∈
      IntermediateField.adjoin (ResidueFieldValuationSubringCarrier s) (Set.range (residueFieldValuationSubring v U hU)) := by
  letI := residueFieldValuationSubring_2 s v hc
  set L := IntermediateField.adjoin (ResidueFieldValuationSubringCarrier s) (Set.range (residueFieldValuationSubring v U hU))
  have aevalEqEvalEval : ∀ (P : MvPolynomial (Fin g) s.v.valuationSubring) h,
      residue v.valuationSubring ⟨MvPolynomial.aeval U (P.map s.v.valuationSubring.subtype), h⟩ ∈ L := by
    intro P h
    rw [isLocalRingEqEval s v hc U hU P h]
    refine IntermediateField.algebra_adjoin_le_adjoin _ _ ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := ht
  by_cases hQ : Q = 0
  · have : (⟨_, hy1⟩ : v.valuationSubring) = 0 := Subtype.ext (by simp [hQ])
    rw [this, map_zero]
    exact zero_mem L
  obtain ⟨c, Q', hc0, hAddBound_19, d, hd⟩ := ValuationComapCondition.cNeMvPolynomial s.v Q hQ
  have hQ1Impl := mvPolynomialEqOne_10 s v U hG Q' hd
  have hBoundedDegreeIdentity_3 : MvPolynomial.aeval U Q = algebraMap AlgebraicClosureCarrier X c * MvPolynomial.aeval U (Q'.map s.v.valuationSubring.subtype) := by
    rw [hAddBound_19, map_mul, MvPolynomial.aeval_C]
  have hvc : 0 < s.v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0)
  have comapAlgebraMap_11 : v (MvPolynomial.aeval U Q) = s.v c := by rw [hBoundedDegreeIdentity_3, map_mul, hQ1Impl, mul_one, hc]
  have hQne : MvPolynomial.aeval U Q ≠ 0 := by
    intro h0; rw [h0, map_zero] at comapAlgebraMap_11; exact hvc.ne' comapAlgebraMap_11.symm
  have hP1 : v (MvPolynomial.aeval U (MvPolynomial.C c⁻¹ * P)) ≤ 1 := by
    have hy' : v (MvPolynomial.aeval U P) ≤ s.v c := by
      have h2 : v (MvPolynomial.aeval U P / MvPolynomial.aeval U Q) ≤ 1 := hy1
      rw [map_div₀, comapAlgebraMap_11, div_le_one hvc] at h2
      exact h2
    rw [map_mul, MvPolynomial.aeval_C, map_mul, hc, map_inv₀]
    exact (inv_mul_le_one₀ hvc).2 hy'
  obtain ⟨P', logHeightInProof_11⟩ := pEqValuationSubring s v U hG _ hP1
  have hcP : MvPolynomial.aeval U P = algebraMap AlgebraicClosureCarrier X c * MvPolynomial.aeval U (P'.map s.v.valuationSubring.subtype) := by
    rw [← logHeightInProof_11, map_mul, MvPolynomial.aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  have hcneImpl : algebraMap AlgebraicClosureCarrier X c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have hPv : v (MvPolynomial.aeval U (P'.map s.v.valuationSubring.subtype)) ≤ 1 := by
    rw [← logHeightInProof_11]; exact hP1
  have hMvPolynomialIdentity_37 : v (MvPolynomial.aeval U (Q'.map s.v.valuationSubring.subtype)) ≤ 1 := hQ1Impl.le
  have hmul : (⟨_, hy1⟩ : v.valuationSubring) * ⟨_, hMvPolynomialIdentity_37⟩ = ⟨_, hPv⟩ := by
    apply Subtype.ext
    change MvPolynomial.aeval U P / MvPolynomial.aeval U Q * _ = _
    rw [hcP, hBoundedDegreeIdentity_3, mul_div_mul_left _ _ hcneImpl, div_mul_cancel₀]
    intro h0
    rw [h0, map_zero] at hQ1Impl
    exact zero_ne_one hQ1Impl
  have hres := congrArg (residue v.valuationSubring) hmul
  rw [map_mul] at hres
  have hNeInProof : residue v.valuationSubring ⟨_, hMvPolynomialIdentity_37⟩ ≠ 0 := by
    rw [Ne, ArithmeticAbelianHeightsCondition_18.residueIff]
    exact fun h => (lt_irrefl _ (hQ1Impl ▸ h))
  rw [← eq_div_iff hNeInProof] at hres
  rw [hres]
  exact div_mem (aevalEqEvalEval P' hPv) (aevalEqEvalEval Q' hMvPolynomialIdentity_37)

theorem isSeparableResidueField (U : Fin g → X) (hU : ∀ i, v (U i) ≤ 1) (hG : ContinuousOnPtsCondition s.v v U) {x : X}
    (hx : v x ≤ 1) (q : X[X]) (hq : ∀ i, q.coeff i ∈ IntermediateField.adjoin AlgebraicClosureCarrier (Set.range U))
    (hq1Impl : ∀ i, v (q.coeff i) ≤ 1) (h0 : v (q.eval x) < 1) (h1 : v (q.derivative.eval x) = 1) :
    letI := residueFieldValuationSubring_2 s v hc
    IsSeparable (IntermediateField.adjoin (ResidueFieldValuationSubringCarrier s) (Set.range (residueFieldValuationSubring v U hU)))
      (residue v.valuationSubring ⟨x, hx⟩) := by
  letI := residueFieldValuationSubring_2 s v hc
  obtain ⟨q', hq'⟩ := (Polynomial.mem_lifts q).1
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap v.valuationSubring X) q).2
      fun n => ⟨⟨q.coeff n, hq1Impl n⟩, rfl⟩)
  have logHeightLeFinrank : ∀ (p : v.valuationSubring[X]) (z : v.valuationSubring),
      ((p.eval z : v.valuationSubring) : X) = (p.map (algebraMap v.valuationSubring X)).eval (z : X) := by
    intro p z
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_hom (algebraMap v.valuationSubring X) z).symm
  refine isSeparableInProof_6 _ (q'.map (residue _)) (fun i => ?_) ?_ ?_
  · rw [Polynomial.coeff_map]
    have hcoefImpl : ((q'.coeff i : v.valuationSubring) : X) = q.coeff i := by
      rw [← hq', Polynomial.coeff_map]; rfl
    have : q'.coeff i = ⟨q.coeff i, hq1Impl i⟩ := Subtype.ext hcoefImpl
    rw [this]
    exact letIInProof_20 s v hc U hU hG (hq i) (hq1Impl i)
  · rw [Polynomial.eval_map, Polynomial.eval₂_hom, ArithmeticAbelianHeightsCondition_18.residueIff, logHeightLeFinrank, hq']
    exact h0
  · rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom, Ne, ArithmeticAbelianHeightsCondition_18.residueIff, logHeightLeFinrank,
      ← Polynomial.derivative_map, hq', h1]
    exact lt_irrefl _

end Valued

section Embedding
variable {E Ω : Type} [Field E] [Field Ω] (w : Valuation Ω ℝ≥0) (f : E →+* Ω) {g : ℕ}

def comapValuationSubring : (w.comap f).valuationSubring →+* w.valuationSubring :=
  (f.comp (w.comap f).valuationSubring.subtype).codRestrict w.valuationSubring fun a => a.2

theorem valuationSubringIdentity_44 (a : (w.comap f).valuationSubring) : ((comapValuationSubring w f a : w.valuationSubring) : Ω) = f a := rfl

instance : IsLocalHom (comapValuationSubring w f) :=
  ⟨fun a ha => (ArithmeticAbelianHeightsCondition_18.isUnitIffAlgebraMap (w.comap f) a).2 ((ArithmeticAbelianHeightsCondition_18.isUnitIffAlgebraMap w _).1 ha)⟩

abbrev residueFieldComap : Algebra (ResidueField (w.comap f).valuationSubring) (ResidueField w.valuationSubring) :=
  (ResidueField.map (comapValuationSubring w f)).toAlgebra

theorem toAlgebraComap (t : Fin g → Ω) (ht : ∀ i, w (t i) ≤ 1)
    (h : letI := f.toAlgebra; ContinuousOnPtsCondition (w.comap f) w t) :
    letI := residueFieldComap w f
    AlgebraicIndependent (ResidueField (w.comap f).valuationSubring) (residueFieldValuationSubring w t ht) := by
  letI := residueFieldComap w f
  rw [algebraicIndependent_iff]
  intro Q hQ
  obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ residue_surjective Q
  by_contra hNeInProof
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hNeInProof
  rw [MvPolynomial.coeff_map, Ne, ArithmeticAbelianHeightsCondition_18.residueIff, not_lt] at hd
  have hcoe : ((MvPolynomial.eval₂ (comapValuationSubring w f) (fun i => (⟨t i, ht i⟩ : w.valuationSubring)) P :
      w.valuationSubring) : Ω) =
        (letI := f.toAlgebra; MvPolynomial.aeval t (P.map (w.comap f).valuationSubring.subtype)) := by
    letI := f.toAlgebra
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left w.valuationSubring.subtype (comapValuationSubring w f) _ P
  have hres : residue _ (MvPolynomial.eval₂ (comapValuationSubring w f) (fun i => (⟨t i, ht i⟩ : w.valuationSubring)) P) =
      MvPolynomial.aeval (residueFieldValuationSubring w t ht) (P.map (residue _)) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
  rw [← hres, ArithmeticAbelianHeightsCondition_18.residueIff, hcoe] at hQ
  letI := f.toAlgebra
  rw [h] at hQ
  refine absurd hQ (not_lt.2 (le_trans hd (Finset.le_sup_of_le (b := d) ?_ ?_)))
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    intro h0
    rw [show ((P.coeff d : (w.comap f).valuationSubring) : E) =
      (w.comap f).valuationSubring.subtype (P.coeff d) from rfl, h0, map_zero] at hd
    exact absurd hd (by simp)
  · rw [MvPolynomial.coeff_map]
    rfl

end Embedding

section Free
variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra AlgebraicClosureCarrier F] [Algebra AlgebraicClosureCarrier E] [Algebra AlgebraicClosureCarrier Ω]
  (s : FieldPointAbsoluteValueStrictData) (w : Valuation Ω ℝ≥0) (a : F →ₐ[AlgebraicClosureCarrier] Ω) (b : E →ₐ[AlgebraicClosureCarrier] Ω)

theorem filterIdentity_17 (hW : AlgebraMapCondition_9 s w) (c : AlgebraicClosureCarrier) : filterInProof_3 w a (algebraMap AlgebraicClosureCarrier F c) = s.v c := by
  show w (a (algebraMap AlgebraicClosureCarrier F c)) = _
  rw [a.commutes, hW.1]

theorem filterLeOne_3 {n : ℕ} (x : Fin n → F)
    (hx : ∀ c : Fin n → AlgebraicClosureCarrier, w (a (∑ i, c i • x i)) = Finset.univ.sup fun i => s.v (c i)) (i : Fin n) :
    filterInProof_3 w a (x i) ≤ 1 := by
  have h := hx (Pi.single i 1)
  have hs : ∑ j, (Pi.single i (1 : AlgebraicClosureCarrier) : Fin n → AlgebraicClosureCarrier) j • x j = x i := by simp [Pi.single_apply]
  rw [hs] at h
  show w (a (x i)) ≤ 1
  rw [h]
  exact Finset.sup_le fun j _ => by by_cases hj : j = i <;> simp [hj]

theorem letIInProof_58 (hW : AlgebraMapCondition_9 s w) {n : ℕ} (x : Fin n → F)
    (hx : ∀ c : Fin n → AlgebraicClosureCarrier, w (a (∑ i, c i • x i)) = Finset.univ.sup fun i => s.v (c i))
    (h1 : ∀ i, filterInProof_3 w a (x i) ≤ 1) :
    letI := residueFieldValuationSubring_2 s (filterInProof_3 w a) (filterIdentity_17 s w a hW)
    LinearIndependent (ResidueFieldValuationSubringCarrier s) (residueFieldValuationSubring (filterInProof_3 w a) x h1) := by
  letI := residueFieldValuationSubring_2 s (filterInProof_3 w a) (filterIdentity_17 s w a hW)
  rw [Fintype.linearIndependent_iff]
  intro γ hγ i
  choose c hc using fun j => residue_surjective (γ j)
  have hsum : residue (filterInProof_3 w a).valuationSubring
      (∑ j, valuationSubringInProof_18 s (filterInProof_3 w a) (filterIdentity_17 s w a hW) (c j) * ⟨x j, h1 j⟩) = 0 := by
    rw [map_sum, ← hγ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Algebra.smul_def, ← hc j, RingHom.algebraMap_toAlgebra, ResidueField.map_residue]
  rw [ArithmeticAbelianHeightsCondition_18.residueIff] at hsum
  have hcoe : ((∑ j, valuationSubringInProof_18 s (filterInProof_3 w a) (filterIdentity_17 s w a hW) (c j) * ⟨x j, h1 j⟩ :
      (filterInProof_3 w a).valuationSubring) : F) = ∑ j, (c j : AlgebraicClosureCarrier) • x j := by
    rw [AddSubmonoidClass.coe_finset_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]; rfl
  rw [hcoe] at hsum
  have hlt : Finset.univ.sup (fun j => s.v (c j : AlgebraicClosureCarrier)) < 1 := (hx fun j => (c j : AlgebraicClosureCarrier)) ▸ hsum
  rw [← hc i]
  exact (ArithmeticAbelianHeightsCondition_18.residueIff s.v (c i)).2
    (lt_of_le_of_lt (Finset.le_sup (f := fun j => s.v (c j : AlgebraicClosureCarrier)) (Finset.mem_univ i)) hlt)

theorem linearIndependentResidueField (hW : AlgebraMapCondition_9 s w) {n : ℕ} (x : Fin n → F) (h1 : ∀ i, w (a (x i)) ≤ 1)
    (H : letI := residueFieldComap w (b : E →+* Ω)
      LinearIndependent (ResidueField (w.comap (b : E →+* Ω)).valuationSubring)
        (residueFieldValuationSubring w (fun i => a (x i)) h1))
    (e : Fin n → E) : w (∑ i, a (x i) * b (e i)) = Finset.univ.sup fun i => w (b (e i)) := by
  letI := residueFieldComap w (b : E →+* Ω)
  set M := Finset.univ.sup fun i => w (b (e i)) with hM
  by_cases hM0Impl : M = 0
  · have he : ∀ i, b (e i) = 0 := fun i => by
      have h := Finset.le_sup (f := fun i => w (b (e i))) (Finset.mem_univ i)
      simp only [← hM, hM0Impl, nonpos_iff_eq_zero, Valuation.zero_iff] at h
      exact h
    simp [he, hM0Impl]
  have hNeInProof : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hM0Impl (by simp [hM, h])
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ hNeInProof fun i => w (b (e i))
  obtain ⟨c, hc⟩ := hW.2 (b (e j))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, ← hj] at hc
    exact hM0Impl hc
  have hvc : 0 < s.v c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hc0)
  have hMc : M = s.v c := hj.trans hc
  set e' : Fin n → E := fun i => algebraMap AlgebraicClosureCarrier E c⁻¹ * e i with heImpl
  have hSubEqMvPolynomial : ∀ i, b (e' i) = algebraMap AlgebraicClosureCarrier Ω c⁻¹ * b (e i) := fun i => by rw [heImpl, map_mul, b.commutes]
  have h1Impl : ∀ i, w.comap (b : E →+* Ω) (e' i) ≤ 1 := fun i => by
    show w (b (e' i)) ≤ 1
    rw [hSubEqMvPolynomial, map_mul, hW.1, map_inv₀]
    exact (inv_mul_le_one₀ hvc).2 (hMc ▸ Finset.le_sup (f := fun i => w (b (e i))) (Finset.mem_univ i))
  have hj1 : w (b (e' j)) = 1 := by rw [hSubEqMvPolynomial, map_mul, hW.1, map_inv₀, hc, inv_mul_cancel₀ hvc.ne']
  have hle : w (∑ i, a (x i) * b (e' i)) ≤ 1 :=
    w.map_sum_le fun i _ => by rw [map_mul]; exact mul_le_one' (h1 i) (h1Impl i)
  have hgeImpl : ¬ w (∑ i, a (x i) * b (e' i)) < 1 := by
    intro hlt
    have h0 : residue w.valuationSubring ⟨_, hle⟩ = 0 := (ArithmeticAbelianHeightsCondition_18.residueIff w _).2 hlt
    have hsum : (⟨_, hle⟩ : w.valuationSubring) =
        ∑ i, comapValuationSubring w (b : E →+* Ω) ⟨e' i, h1Impl i⟩ * ⟨a (x i), h1 i⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finset_sum]
      show (∑ i, a (x i) * b (e' i)) = _
      exact Finset.sum_congr rfl fun i _ => mul_comm (a (x i)) (b (e' i))
    rw [hsum, map_sum] at h0
    have h2 := Fintype.linearIndependent_iff.1 H (fun i => residue _ ⟨e' i, h1Impl i⟩)
      (Eq.trans (Finset.sum_congr rfl fun i _ => by
        rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, ResidueField.map_residue, map_mul]) h0) j
    rw [ArithmeticAbelianHeightsCondition_18.residueIff] at h2
    exact lt_irrefl _ (hj1 ▸ h2)
  have hcc : algebraMap AlgebraicClosureCarrier Ω c * algebraMap AlgebraicClosureCarrier Ω c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
  have hsum : ∑ i, a (x i) * b (e i) = algebraMap AlgebraicClosureCarrier Ω c * ∑ i, a (x i) * b (e' i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hSubEqMvPolynomial]
    linear_combination -(a (x i) * b (e i)) * hcc
  rw [hsum, map_mul, hW.1, le_antisymm hle (not_lt.1 hgeImpl), mul_one, hMc]

theorem filterFilterIdentity (hW : AlgebraMapCondition_9 s w)
    (H : ∀ (n : ℕ) (x : Fin n → F) (h1 : ∀ i, filterInProof_3 w a (x i) ≤ 1),
      (letI := residueFieldValuationSubring_2 s (filterInProof_3 w a) (filterIdentity_17 s w a hW);
        LinearIndependent (ResidueFieldValuationSubringCarrier s) (residueFieldValuationSubring (filterInProof_3 w a) x h1)) →
      letI := residueFieldComap w (b : E →+* Ω);
      LinearIndependent (ResidueField (w.comap (b : E →+* Ω)).valuationSubring)
        (residueFieldValuationSubring w (fun i => a (x i)) h1)) :
    LeadInlCarrier s w a b := by
  intro n x hx e
  have h1 := filterLeOne_3 s w a x hx
  exact linearIndependentResidueField s w a b hW x h1
    (H n x h1 (letIInProof_58 s w a hW x hx h1)) e

end Free

end Arithmetic.AbelianHeights.SmoothPlaces.ZModCarrier
