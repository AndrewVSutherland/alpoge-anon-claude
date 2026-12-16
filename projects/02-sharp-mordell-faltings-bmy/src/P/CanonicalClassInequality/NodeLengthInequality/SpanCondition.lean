import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

namespace LamFramesCondition_4

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem topIdentity_79 {S : FintFieldAlgRedData L} {β : S.endInProof} (h : β ∉ S.rangeBound) : S.topInProof β = β := by
  by_contra h'
  exact h (by simpa [FintFieldAlgRedData.rangeBound] using h')

theorem topMemRangeBound {S : FintFieldAlgRedData L} {β : S.endInProof} (h : β ∈ S.rangeBound) : S.topInProof β ∈ S.rangeBound := by
  simp only [FintFieldAlgRedData.rangeBound, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h ⊢
  rw [S.hTopIdentity]
  exact Ne.symm h

theorem genIdentity_32 {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} (hM : IdealMvPolynomialCutMoveData X b M)
    {β : S.endInProof} (h : β ∈ S.rangeBound) : M.gen X (S.topInProof β) = -M.gen X β := by
  obtain ⟨c, hc, -, hpq⟩ := (hM.par β).2.2 h
  have hp : M.par β ≠ 0 := fun hp => hc (by simpa [hp] using hpq.symm)
  have hq : M.par (S.topInProof β) ≠ 0 := fun hq => hc (by simpa [hq] using hpq.symm)
  have hD : M.par β * X.D (M.par (S.topInProof β)) + M.par (S.topInProof β) * X.D (M.par β) = 0 := by
    have e := X.D.leibniz (M.par β) (M.par (S.topInProof β))
    rw [hpq, X.D.map_algebraMap, smul_eq_mul, smul_eq_mul] at e
    exact e.symm
  simp only [EtaleCoordinates.gen, h, topMemRangeBound h, ↓reduceIte]
  by_cases hd : X.D (M.par β) = 0
  · have hd' : X.D (M.par (S.topInProof β)) = 0 := by
      rw [hd, mul_zero, add_zero] at hD
      exact (mul_eq_zero.1 hD).resolve_left hp
    simp [hd, hd']
  · have hd' : X.D (M.par (S.topInProof β)) ≠ 0 := fun hd' => by
      rw [hd', mul_zero, zero_add] at hD
      exact (mul_eq_zero.1 hD).elim hq hd
    rw [eq_neg_iff_add_eq_zero, div_add_div _ _ hd' hd, div_eq_zero_iff]
    left
    linear_combination hD

theorem topIdentity_68 {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} (hM : IdealMvPolynomialCutMoveData X b M)
    (β : S.endInProof) (x : F) : M.v (S.topInProof β).1 (x / M.gen X (S.topInProof β)) = M.v (S.topInProof β).1 (x / M.gen X β) := by
  by_cases h : β ∈ S.rangeBound
  · rw [genIdentity_32 hM h, div_neg, Valuation.map_neg]
  · rw [topIdentity_79 h]

theorem algebraMapBound {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} (hM : IdealMvPolynomialCutMoveData X b M)
    (i : S.ι) (c : Ω) (x : F) : M.v i (algebraMap Ω F c * x) = b c * M.v i x := by
  rw [map_mul, hM.ext]

theorem xLtOne {x : ℝ≥0} (h : 0 < logLeNatAbs x) : x < 1 := by
  have hx : x ≠ 0 := by rintro rfl; simp [logLeNatAbs] at h
  have hl : Real.log x < 0 := by simp only [logLeNatAbs] at h; linarith
  exact_mod_cast (Real.log_neg_iff (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hx))).1 hl

theorem oneLtX {x : ℝ≥0} (h : logLeNatAbs x < 0) : 1 < x := by
  have hx : x ≠ 0 := by rintro rfl; simp [logLeNatAbs] at h
  have hl : 0 < Real.log x := by simp only [logLeNatAbs] at h; linarith
  by_contra hle
  push Not at hle
  have := Real.log_nonpos (NNReal.coe_nonneg x) (by exact_mod_cast hle)
  linarith

theorem supportMonomialBound (k : SchemeBranchSmoothCurveIntegralData) {t : Ω} (hB : ElimInrCondition L t) (b : FieldPointAbsoluteValueStrictData L t) (d : Derivation ℤ Ω Ω) (hd : d t = 1)
    (hL : ∀ c, d (algebraMap L Ω c) = 0) :
    ∃ c : L, ∀ x, b.1 (((t - algebraMap L Ω c) • d) x) ≤ b.1 x := by
  have key : ∀ (c : L) (u : Ω), u ≠ 0 → b.1 u < 1 → b.1 (((t - algebraMap L Ω c) • d) u) ≤ b.1 u →
      ∃ c : L, ∀ x, b.1 (((t - algebraMap L Ω c) • d) x) ≤ b.1 x := fun c u hu hu1 hdu =>
    ⟨c, (k.derivativeCondition_2 L Ω t hB b _ u (fun c' => ⟨0, by simp [Derivation.smul_apply, hL]⟩) hu hu1 hdu).1⟩
  rcases b.2.2 with h | ⟨c, h⟩
  · have ht : 1 < b.1 t := oneLtX (by rw [h]; norm_num)
    have ht0Impl : t ≠ 0 := by rintro rfl; simp at ht
    refine key 0 t⁻¹ (inv_ne_zero ht0Impl) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ ht) (le_of_eq ?_)
    rw [Derivation.smul_apply, Derivation.leibniz_inv, hd, map_zero, sub_zero, smul_eq_mul, smul_eq_mul, mul_one,
      pow_two, mul_neg, ← mul_assoc, mul_inv_cancel₀ ht0Impl, one_mul, Valuation.map_neg]
  · have hu1 : b.1 (t - algebraMap L Ω c) < 1 := xLtOne (by rw [h]; norm_num)
    have hu0 : t - algebraMap L Ω c ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h
      simp [logLeNatAbs] at h
    refine key c _ hu0 hu1 (le_of_eq ?_)
    rw [Derivation.smul_apply, map_sub, hd, hL, sub_zero, smul_eq_mul, mul_one]

theorem parMem [IrreducibleSubmoduleCondition Ω F] (hC : CardInjectiveSupportMonomialPrimes) (y : PlaceImpl Ω F) {a g : F} (h : y.oneLeFinrank (y.valuationIdentity g) a) :
    a / g ∈ y.R := by
  by_cases hg : g = 0
  · simp [hg]
  · exact (comapIffValuation_5 y.R hg).1 ((valuationIffValuationIdentity hC y hg).2 h)

theorem lamEqGen {ρ : ℕ} (T φ analyticAtGtPolynomial ad f₀ gen : F) (κ hh lam f : Fin ρ → F) :
    ((f₀ - φ + ∑ j, T * κ j * (lam j - f j)) - (f₀ - ∑ j, T * κ j * f j)) / gen =
      (T * analyticAtGtPolynomial / ad - φ) / gen - T * ((analyticAtGtPolynomial / ad - ∑ j, κ j * hh j) / gen) -
        ∑ j, T * κ j * ((hh j - lam j) / gen) := by
  have h1 : ∑ j, T * κ j * (lam j - f j) = ∑ j, T * κ j * lam j - ∑ j, T * κ j * f j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ j, T * κ j * ((hh j - lam j) / gen) = (∑ j, T * κ j * hh j - ∑ j, T * κ j * lam j) / gen := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : T * ((analyticAtGtPolynomial / ad - ∑ j, κ j * hh j) / gen) = (T * analyticAtGtPolynomial / ad - ∑ j, T * κ j * hh j) / gen := by
    rw [show ∑ j, T * κ j * hh j = T * ∑ j, κ j * hh j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
    ring
  rw [h1, h2, h3]
  ring

theorem lamIdentity_116 {ρ : ℕ} (T analyticAtGtPolynomial ad f₀ gen : F) (κ lam f : Fin ρ → F) :
    T * (∑ j, κ j * lam j - analyticAtGtPolynomial / ad) / gen =
      ((f₀ - T * analyticAtGtPolynomial / ad + ∑ j, T * κ j * (lam j - f j)) - (f₀ - ∑ j, T * κ j * f j)) / gen := by
  have h1 : ∑ j, T * κ j * (lam j - f j) = ∑ j, T * κ j * lam j - ∑ j, T * κ j * f j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h4 : T * ∑ j, κ j * lam j = ∑ j, T * κ j * lam j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, mul_sub, h4]
  ring

theorem sumIdentity_544 {ρ : ℕ} (x y z : F) (c l : Fin ρ → F) :
    (x - y + ∑ j, c j * l j) / z = -((y - x) / z) + ∑ j, c j * (l j / z) := by
  rw [add_div, Finset.sum_div]
  simp only [mul_div_assoc]
  ring

end LamFramesCondition_4

open LamFramesCondition_4 in
theorem spanCondition : SpanCondition_8 := by
  intro k prodEqZero hR hK L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF
  have hM := hP.model
  obtain ⟨d0, hLift_14, hLift_10, liftInProof_67⟩ := hE.lift
  obtain ⟨c, hc⟩ := supportMonomialBound k hB b d0 hLift_14 hLift_10
  refine ⟨c, ?_⟩
  set τ := t - algebraMap L Ω c
  have hlift : RedAlgebraMapMapAlgebraMapOnFunData (τ • d0) (τ • E.a) := fun x => by
    rw [Derivation.smul_apply, Derivation.smul_apply, liftInProof_67 x, Algebra.smul_def, smul_eq_mul, map_mul]
  obtain ⟨-, θ, hθ, -⟩ := k.pairing Ω F E.X
  have hmem : ∀ j, η j ∈ E.X.R 2 0 := fun j => by
    rw [← hE.span]
    exact Submodule.subset_span ⟨j, rfl⟩
  have mulIdentity_8 : ∀ j, flipCondition E.X (τ • E.a) (η j) = τ * E.κ j := fun j => by
    rw [show flipCondition E.X (τ • E.a) (η j) = θ (τ • d0) ⟨η j, hmem j⟩ from hθ _ _ hlift ⟨η j, hmem j⟩,
      hE.pair j, show flipCondition E.X E.a (η j) = θ d0 ⟨η j, hmem j⟩ from hθ _ _ liftInProof_67 ⟨η j, hmem j⟩,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
  obtain ⟨C, hC⟩ := k.family L Ω F t hB E.X
  have valuationWithZero_4 : ∀ j, b.1 (τ * E.κ j) ≤ sSupInProof E.X 2 b.1 (η j) := fun j => by
    have h := k.bundleInProof_2 L Ω F t hB hg C b (τ • d0) (τ • E.a) hlift (.inl hc) (η j) (by rw [hC]; exact hmem j)
    rw [← mulIdentity_8 j]
    simpa only [MvPolynomialDenCondition.ν, hC] using h
  have hwb : ∀ j, w j ≠ 0 ∧ b.1 (w j) ≤ 1 := fun j => by
    by_cases h : ∃ β ∈ P, io β = j
    · obtain ⟨β, hβ, rfl⟩ := h
      obtain ⟨c', hc', hb', hpq⟩ := (hM.par β).2.2 (hP.sub hβ)
      have e := (algebraMap Ω F).injective ((hA.width β hβ).symm.trans hpq)
      rw [e]
      exact ⟨hc', hb'.le⟩
    · push Not at h
      rw [hA.one j h]
      simp
  have hcnImpl : ∀ j, sSupInProof E.X 2 b.1 (η j) = b.1 (w j) := fun j => by
    have h := hA.on (Pi.single j (w j) : Fin ρ → Ω)
    have hs : ∑ i, (Pi.single j (w j) : Fin ρ → Ω) i • (w i)⁻¹ • η i = η j := by
      rw [Fintype.sum_eq_single j (fun i hi => by simp [hi]), Pi.single_eq_same, smul_smul,
        mul_inv_cancel₀ (hwb j).1, one_smul]
    have hsup : (Finset.univ.sup fun i => b.1 ((Pi.single j (w j) : Fin ρ → Ω) i)) = b.1 (w j) := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
      · by_cases hi : i = j
        · subst hi
          simp
        · simp [hi]
      · simpa using Finset.le_sup (f := fun i => b.1 ((Pi.single j (w j) : Fin ρ → Ω) i)) (Finset.mem_univ j)
    rw [← hs, ← hsup]
    exact h
  have hbase : ∀ j, b.1 (τ * E.κ j) ≤ b.1 (w j) := fun j => (valuationWithZero_4 j).trans_eq (hcnImpl j)
  have hcj : ∀ j, b.1 (τ * E.κ j) ≤ 1 := fun j => (hbase j).trans (hwb j).2
  obtain ⟨⟨f₀, hf₀⟩, hloc⟩ := hK L Ω F t hB E.X b S M hM.pre (τ • d0) (τ • E.a) hlift hc
  have hordImpl : ∀ β y, M.Over y β → y.valuationIdentity (M.gen E.X β) = E.X.K y :=
    (k.form.formsImpl L Ω F t hB hg E.X b S M hM).2.1
  obtain ⟨g, hgdef⟩ : ∃ g : F, g = f₀ - ∑ j, algebraMap Ω F τ * algebraMap Ω F (E.κ j) * f j := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : S.endInProof → F, ∀ β, g' β = f₀ - (τ • E.a) (M.par β) / E.X.D (M.par β) +
      ∑ j, algebraMap Ω F τ * algebraMap Ω F (E.κ j) * (lam β j - f j) := ⟨_, fun _ => rfl⟩
  have hy : ∀ β y, M.Over y β → (g' β - g) / M.gen E.X β ∈ y.R := by
    intro β y hyo
    have hK1 := (k.aevalEqAlgebraMap.placeCondition_2 Ω F y _).2 ((hloc β).1 y hyo)
    rw [show (τ • E.a) y.aevalIff_4 = algebraMap Ω F τ * E.a y.aevalIff_4 by
      rw [Derivation.smul_apply, Algebra.smul_def]] at hK1
    have hR1 : (E.a y.aevalIff_4 / E.X.D y.aevalIff_4 - ∑ j, algebraMap Ω F (E.κ j) * E.prodMemF y.R j) / M.gen E.X β ∈ y.R := by
      apply parMem k.aevalEqAlgebraMap y
      rw [hordImpl β y hyo]
      simpa only [Algebra.smul_def] using hE.reg y
    have hF1Impl : ∀ j, (E.prodMemF y.R j - lam β j) / M.gen E.X β ∈ y.R := fun j =>
      (k.aevalEqAlgebraMap.placeCondition_2 Ω F y _).2 (hF.reg β y hyo j)
    rw [hg' β, hgdef, lamEqGen (algebraMap Ω F τ) _ (E.a y.aevalIff_4) (E.X.D y.aevalIff_4) f₀ (M.gen E.X β)
      (fun j => algebraMap Ω F (E.κ j)) (E.prodMemF y.R) (lam β) f]
    exact sub_mem (sub_mem hK1 (mul_mem (y.hAlgebraMapMemR τ) hR1))
      (sum_mem fun j _ => mul_mem (mul_mem (y.hAlgebraMapMemR τ) (y.hAlgebraMapMemR _)) (hF1Impl j))
  have htermImpl : ∀ i j (x : F), M.v i x ≤ 1 →
      M.v i (algebraMap Ω F τ * algebraMap Ω F (E.κ j) * x) ≤ 1 := fun i j x hx => by
    rw [← map_mul, algebraMapBound hM]
    exact mul_le_one' (hcj j) hx
  have hv1 : ∀ β, M.v β.1 (g' β / M.gen E.X β) ≤ 1 := fun β => by
    rw [hg' β, sumIdentity_544]
    refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact (hf₀ β).1) ?_
    exact Valuation.map_sum_le _ fun j _ => htermImpl _ j _ (hF.isOpenMemTarget β j)
  have hgg : ∀ i (x : F), M.v i (x / x) ≤ 1 := fun i x => by
    by_cases hx : x = 0 <;> simp [hx]
  have hv2Impl : ∀ β, M.v (S.topInProof β).1 (g' β / M.gen E.X β) ≤ 1 := fun β => by
    rw [hg' β, sumIdentity_544]
    refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact (hf₀ β).2) ?_
    refine Valuation.map_sum_le _ fun j _ => ?_
    have e : lam β j - f j = (lam (S.topInProof β) j - f j) - (if (β ∈ P ∨ S.topInProof β ∈ P) ∧ j = io β then
        M.gen E.X β / (M.par β * M.par (S.topInProof β)) else 0) := by
      rw [hF.jumpImpl β j]
      ring
    rw [e, sub_div, mul_sub]
    refine Valuation.map_sub_le _ (htermImpl _ j _ (by rw [← topIdentity_68 hM]; exact hF.isOpenMemTarget (S.topInProof β) j)) ?_
    split_ifs with hcondImpl
    · have hpp : M.par β * M.par (S.topInProof β) = algebraMap Ω F (w j) := by
        obtain ⟨hSubalgebraEqUnfold | hSubalgebraEqUnfold, rfl⟩ := hcondImpl
        · exact hA.width β hSubalgebraEqUnfold
        · have e' := hA.width (S.topInProof β) hSubalgebraEqUnfold
          rw [S.hTopIdentity, hA.topInProof, mul_comm] at e'
          exact e'
      rw [hpp, show algebraMap Ω F τ * algebraMap Ω F (E.κ j) * (M.gen E.X β / algebraMap Ω F (w j) / M.gen E.X β) =
          algebraMap Ω F (τ * E.κ j * (w j)⁻¹) * (M.gen E.X β / M.gen E.X β) by
        simp only [map_mul, map_inv₀]
        ring, algebraMapBound hM]
      have hw : b.1 (τ * E.κ j * (w j)⁻¹) ≤ 1 :=
        calc b.1 (τ * E.κ j * (w j)⁻¹) = b.1 (τ * E.κ j) * b.1 (w j)⁻¹ := map_mul _ _ _
          _ ≤ b.1 (w j) * b.1 (w j)⁻¹ := mul_le_mul_of_nonneg_right (hbase j) (by positivity)
          _ = 1 := by rw [← map_mul, mul_inv_cancel₀ (hwb j).1, map_one]
      exact mul_le_one' hw (hgg _ _)
    · simp
  have dualNumber_35 : ∀ β, M.v β.1 (g / M.gen E.X β) ≤ 1 :=
    hR L Ω F t hB hg E.X b S M hM P hP g fun β => ⟨g' β, hv1 β, hv2Impl β, fun y hyo => by
      rw [← neg_sub, neg_div]
      exact (k.aevalEqAlgebraMap.placeCondition_2 Ω F y _).1 (neg_mem (hy β y hyo))⟩
  refine ⟨fun j => hcj j, fun β => ?_, fun β o ho => ?_⟩
  · have hX : τ • (∑ j, E.κ j • lam β j - E.a (M.par β) / E.X.D (M.par β)) / M.gen E.X β =
        (g' β - g) / M.gen E.X β := by
      rw [hg' β, hgdef]
      simp only [Derivation.smul_apply, Algebra.smul_def]
      exact lamIdentity_116 _ _ _ _ _ _ _ _
    rw [hX]
    simp only [EtaleCoordinates.idealMvPowerSeries, Set.mem_ofPred_eq]
    refine ⟨fun y hyo => (k.aevalEqAlgebraMap.placeCondition_2 Ω F y _).1 (hy β y hyo), ?_, ?_⟩ <;> rw [sub_div]
    · exact Valuation.map_sub_le _ (hv1 β) (dualNumber_35 β)
    · exact Valuation.map_sub_le _ (hv2Impl β) (by rw [← topIdentity_68 hM]; exact dualNumber_35 (S.topInProof β))
  · have h := ((hloc β).2 o ho).1
    convert h using 1
    simp only [Derivation.smul_apply, Algebra.smul_def]
    ring

end Arithmetic.Parshin.CanonicalClassInequality
