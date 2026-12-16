module
public import P.FaltingsHeightBounds.GaussValuationResidues.Reduce

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
namespace ValuationComapCondition
open IsLocalRing ArithmeticAbelianHeightsCondition_18
open scoped NNReal

section ConeAnalyticOnNhdCondition
variable {K : Type} [Field K] (u : Valuation K ℝ≥0)

theorem cNeMvPolynomial {σ : Type} (P : MvPolynomial σ K) (hP : P ≠ 0) :
    ∃ (c : K) (Q : MvPolynomial σ u.valuationSubring), c ≠ 0 ∧
      P = MvPolynomial.C c * Q.map u.valuationSubring.subtype ∧ ∃ d, u (Q.coeff d : K) = 1 := by
  classical
  have hNeInProof : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => hP (MvPolynomial.support_eq_empty.1 h)
  obtain ⟨d₀, h₀, hmax⟩ := P.support.exists_max_image (fun d => u (P.coeff d)) hNeInProof
  set c := P.coeff d₀ with hCEqAdd
  have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.1 h₀
  have hpos : 0 < u c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff u).2 hc0)
  have hle : ∀ d, u (P.coeff d) ≤ u c := fun d => by
    by_cases hd : P.coeff d = 0
    · simp [hd]
    · exact hmax d (MvPolynomial.mem_support_iff.2 hd)
  have hmem : MvPolynomial.C c⁻¹ * P ∈ Set.range (MvPolynomial.map u.valuationSubring.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 ha
    refine ⟨⟨_, ?_⟩, rfl⟩
    show u ((MvPolynomial.C c⁻¹ * P).coeff d) ≤ 1
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    exact (inv_mul_le_one₀ hpos).2 (hle d)
  obtain ⟨Q, hQ⟩ := hmem
  refine ⟨c, Q, hc0, ?_, d₀, ?_⟩
  · rw [hQ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  · have := congrArg (fun p : MvPolynomial σ K => p.coeff d₀) hQ
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, ← hCEqAdd] at this
    change u (u.valuationSubring.subtype (Q.coeff d₀)) = 1
    rw [this, map_mul, map_inv₀, inv_mul_cancel₀ hpos.ne']

end ConeAnalyticOnNhdCondition

section Tower
variable {E F : Type} [Field E] [Field F] [Algebra E F] (v : Valuation F ℝ≥0)

def comapAlgebraMap_9 : (v.comap (algebraMap E F)).valuationSubring →+* v.valuationSubring :=
  ((algebraMap E F).comp (v.comap (algebraMap E F)).valuationSubring.subtype).codRestrict
    v.valuationSubring fun a => by
      show v (algebraMap E F (a : E)) ≤ 1
      exact a.2

theorem valuationSubringAlgebraMap_7 (a : (v.comap (algebraMap E F)).valuationSubring) :
    ((comapAlgebraMap_9 (E := E) v a : v.valuationSubring) : F) = algebraMap E F a := rfl

instance : IsLocalHom (comapAlgebraMap_9 (E := E) v) := ⟨fun a ha => by
  rw [ArithmeticAbelianHeightsCondition_18.isUnitIffAlgebraMap] at ha ⊢
  exact ha⟩

def subfieldResidueField : Subfield (ResidueField v.valuationSubring) :=
  (ResidueField.map (comapAlgebraMap_9 (E := E) v)).fieldRange

theorem yMembership_21 {y : ResidueField v.valuationSubring} :
    y ∈ subfieldResidueField (E := E) v ↔ ∃ a, residue _ (comapAlgebraMap_9 (E := E) v a) = y := by
  rw [subfieldResidueField, RingHom.mem_fieldRange]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective z
    exact ⟨c, (ResidueField.map_residue _ _).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨residue _ c, ResidueField.map_residue _ _⟩

def comapAlgebraMap_3 : (v.comap (algebraMap E F)).valuationSubring →+* subfieldResidueField (E := E) v :=
  (ResidueField.map (comapAlgebraMap_9 (E := E) v)).rangeRestrictField.comp (residue _)

theorem residueFieldValuationSubring_3 (a : (v.comap (algebraMap E F)).valuationSubring) :
    ((comapAlgebraMap_3 (E := E) v a : subfieldResidueField (E := E) v) : ResidueField v.valuationSubring) = residue _ (comapAlgebraMap_9 (E := E) v a) :=
  ResidueField.map_residue _ _

theorem algebraMapZeroMemClass (a : (v.comap (algebraMap E F)).valuationSubring) :
    comapAlgebraMap_3 (E := E) v a = 0 ↔ v (algebraMap E F a) < 1 := by
  rw [← ZeroMemClass.coe_eq_zero, residueFieldValuationSubring_3, ArithmeticAbelianHeightsCondition_18.residueIff, valuationSubringAlgebraMap_7]

theorem residueValuationSubring_2 {ι : Type} (y : ι → F) (hy : ∀ i, v (y i) ≤ 1)
    (h : AlgebraicIndependent (subfieldResidueField (E := E) v) fun i => residue v.valuationSubring ⟨y i, hy i⟩) :
    AlgebraicIndependent E y := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hNeInProof
  obtain ⟨c, Q, hc0, hPQ, d, hd⟩ := cNeMvPolynomial (v.comap (algebraMap E F)) P hNeInProof
  let y' : ι → v.valuationSubring := fun i => ⟨y i, hy i⟩
  have hcoe : ((MvPolynomial.eval₂ (comapAlgebraMap_9 (E := E) v) y' Q : v.valuationSubring) : F) =
      MvPolynomial.aeval y (Q.map (v.comap (algebraMap E F)).valuationSubring.subtype) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left v.valuationSubring.subtype (comapAlgebraMap_9 (E := E) v) y' Q
  have hres : residue _ (MvPolynomial.eval₂ (comapAlgebraMap_9 (E := E) v) y' Q) =
      MvPolynomial.aeval (fun i => residue _ (y' i)) (Q.map (comapAlgebraMap_3 (E := E) v)) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
  have h0 : MvPolynomial.aeval y (Q.map (v.comap (algebraMap E F)).valuationSubring.subtype) = 0 := by
    rw [hPQ, map_mul, MvPolynomial.aeval_C] at hP
    exact (mul_eq_zero.1 hP).resolve_left ((map_ne_zero (algebraMap E F)).2 hc0)
  have h1 : MvPolynomial.aeval (fun i => residue _ (y' i)) (Q.map (comapAlgebraMap_3 (E := E) v)) = 0 := by
    rw [← hres, ArithmeticAbelianHeightsCondition_18.residueIff, hcoe, h0, map_zero]
    exact zero_lt_one
  have h2 := congrArg (fun p : MvPolynomial ι (subfieldResidueField (E := E) v) => p.coeff d) ((algebraicIndependent_iff.1 h) _ h1)
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
  rw [algebraMapZeroMemClass] at h2
  exact (ne_of_lt h2) hd

end Tower

theorem isTranscendenceBasisInProof_4 {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] {n : ℕ} {y : Fin n → K}
    (h : BijectiveOfRealCondition AlgebraicClosureCarrier y) : IsTranscendenceBasis AlgebraicClosureCarrier y := by
  refine h.1.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  haveI := h.2
  infer_instance

theorem schemeIdentity {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {s : FieldPointAbsoluteValueStrictData} {v : Valuation F ℝ≥0} {G : ℕ}
    {T : Fin G → F} (hG : ContinuousOnPtsCondition s.v v T) (c : AlgebraicClosureCarrier) : v (algebraMap AlgebraicClosureCarrier F c) = s.v c := by
  classical
  have h := hG (MvPolynomial.C c)
  rw [MvPolynomial.aeval_C] at h
  rw [h]
  by_cases h0 : c = 0
  · simp [h0]
  refine le_antisymm (Finset.sup_le fun d _ => ?_) (Finset.le_sup_of_le (b := 0) ?_ ?_)
  · rw [MvPolynomial.coeff_C]
    split_ifs <;> simp
  · simp [MvPolynomial.mem_support_iff, h0]
  · simp

theorem oneBound_376 {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {s : FieldPointAbsoluteValueStrictData} {v : Valuation F ℝ≥0} {G : ℕ}
    {T : Fin G → F} (hG : ContinuousOnPtsCondition s.v v T) (i : Fin G) : v (T i) ≤ 1 := by
  classical
  have h := hG (MvPolynomial.X i)
  rw [MvPolynomial.aeval_X] at h
  rw [h]
  refine Finset.sup_le fun d _ => ?_
  rw [MvPolynomial.coeff_X']
  split_ifs <;> simp

end ValuationComapCondition

open ValuationComapCondition ArithmeticAbelianHeightsCondition_18 IsLocalRing in
public theorem algebraMapSchemeIdentity : ValuationConditionCondition_49 := by
  intro distCone E F _ _ _ _ _ _ s v g G x T hx hT hG
  classical
  have hc : ∀ c, v (algebraMap AlgebraicClosureCarrier F c) = s.v c := schemeIdentity hG
  have coefficientNormInProof : ∀ i, v (T i) ≤ 1 := oneBound_376 hG
  have hKBound : valueEqZero_23 s v hc ≤ subfieldResidueField (E := E) v := by
    intro y hy
    obtain ⟨c, rfl⟩ := (valuationSubringIff_3 s v hc).1 hy
    refine (yMembership_21 v).2 ⟨⟨algebraMap AlgebraicClosureCarrier E c, ?_⟩, ?_⟩
    · show v (algebraMap E F (algebraMap AlgebraicClosureCarrier E c)) ≤ 1
      rw [← IsScalarTower.algebraMap_apply, hc]
      exact c.2
    · congr 1
      exact Subtype.ext (IsScalarTower.algebraMap_apply AlgebraicClosureCarrier E F c).symm
  set k := valueEqZero_23 s v hc
  set K := subfieldResidueField (E := E) v
  letI : Algebra k K := (Subfield.inclusion hKBound).toAlgebra
  haveI : IsScalarTower k K (ResidueField v.valuationSubring) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hE : Algebra.trdeg AlgebraicClosureCarrier E = g := by
    rw [← (isTranscendenceBasisInProof_4 hx).cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hF : Algebra.trdeg AlgebraicClosureCarrier F = G := by
    rw [← (isTranscendenceBasisInProof_4 hT).cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hEF : (g : Cardinal) + Algebra.trdeg E F = G := by
    rw [← hE, ← hF]; exact trdeg_add_eq AlgebraicClosureCarrier E (A := F)
  have hκ : (G : Cardinal) ≤ Algebra.trdeg k (ResidueField v.valuationSubring) := by
    simpa using (algebraicIndependent_4 s v hc T coefficientNormInProof hG).cardinalMk_le_trdeg
  have hTrdegEqBy_3 : Algebra.trdeg K (ResidueField v.valuationSubring) ≤ Algebra.trdeg E F := by
    obtain ⟨S, hS⟩ := exists_isTranscendenceBasis K (ResidueField v.valuationSubring)
    rw [← hS.cardinalMk_eq_trdeg]
    choose a ha using fun z : S => residue_surjective (z : ResidueField v.valuationSubring)
    have hind := residueValuationSubring_2 (E := E) v (fun z => ((a z : v.valuationSubring) : F))
      (fun z => (a z).2) (by convert hS.1 using 1; funext z; exact ha z)
    exact hind.cardinalMk_le_trdeg
  have haddImpl := trdeg_add_eq k K (A := ResidueField v.valuationSubring)
  have hg : (g : Cardinal) ≤ Algebra.trdeg k K := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (hlt.trans ((Cardinal.natCast_lt_aleph0 (n := g))))
    have hfin : Algebra.trdeg E F < Cardinal.aleph0 :=
      lt_of_le_of_lt (le_add_self.trans hEF.le) ((Cardinal.natCast_lt_aleph0 (n := G)))
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hfin
    obtain ⟨m', hm'⟩ := Cardinal.lt_aleph0.1 (hTrdegEqBy_3.trans_lt hfin)
    rw [hm] at hEF hTrdegEqBy_3
    rw [hm'] at hTrdegEqBy_3 haddImpl
    rw [hn] at hlt haddImpl
    rw [← haddImpl] at hκ
    norm_cast at hEF hTrdegEqBy_3 hlt hκ
    omega
  obtain ⟨S', hS'⟩ := exists_isTranscendenceBasis k K
  rw [← hS'.cardinalMk_eq_trdeg, ← Cardinal.mk_fin, Cardinal.le_def] at hg
  obtain ⟨f⟩ := hg
  have hz : AlgebraicIndependent k fun i => ((f i : S') : K) := hS'.1.comp f f.injective
  choose a ha using fun i => (yMembership_21 (E := E) v).1 (f i : S').1.2
  set T' : Fin g → E := fun i => ((a i : (v.comap (algebraMap E F)).valuationSubring) : E)
  have hScEqHT : ∀ i, v ((algebraMap E F ∘ T') i) ≤ 1 := fun i => (a i).2
  have hres : AlgebraicIndependent k (residueFieldValuationSubring v (algebraMap E F ∘ T') hScEqHT) := by
    have := hz.map' (f := IsScalarTower.toAlgHom k K (ResidueField v.valuationSubring)) Subtype.val_injective
    convert this using 1
    funext i
    exact ha i
  have errInProof_15 := residueValuationSubring s v hc _ hScEqHT hres
  have hGE : ContinuousOnPtsCondition s.v (v.comap (algebraMap E F)) T' := fun P => by
    rw [Valuation.comap_apply, ← MvPolynomial.aeval_algebraMap_apply]
    exact errInProof_15 P
  have hind : AlgebraicIndependent AlgebraicClosureCarrier T' := by
    rw [algebraicIndependent_iff]
    intro P hP
    have h0 := hGE P
    rw [hP, map_zero] at h0
    by_contra hNeInProof
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hNeInProof
    have hle := Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd)
    rw [← h0] at hle
    exact hd ((Valuation.zero_iff _).1 (le_antisymm hle zero_le'))
  exact ⟨T', ((distCone AlgebraicClosureCarrier E g x).2.2 hx).2.1 T' hind, hGE⟩

end Arithmetic.AbelianHeights.Dual
