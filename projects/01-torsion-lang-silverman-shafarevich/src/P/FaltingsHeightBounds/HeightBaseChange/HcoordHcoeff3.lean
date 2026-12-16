module
public import P.FaltingsHeightBounds.GoodReduction.KL

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain Module Arithmetic.AbelianHeights.IsFieldOfForallProductMapRightTheory

section UltrafilterTendstoAtTopRepData

private def eReal_8 (r : ℝ) (hr : 0 < r) : EReal ≃o EReal where
  toFun x := (r : EReal) * x
  invFun x := ((r⁻¹ : ℝ) : EReal) * x
  left_inv x := by
    simp only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hr.ne', EReal.coe_one, one_mul]
  right_inv x := by
    simp only [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hr.ne', EReal.coe_one, one_mul]
  map_rel_iff' {x y} := by
    show (r : EReal) * x ≤ r * y ↔ x ≤ y
    constructor
    · intro h
      have h' := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_nonneg.mpr hr.le))
      simpa only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hr.ne', EReal.coe_one, one_mul]
        using h'
    · exact fun h => mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hr.le)

private lemma eRealIdentity_4 (r : ℝ) (hr : 0 < r) (x : EReal) :
    eReal_8 r hr x = (r : EReal) * x := rfl

end UltrafilterTendstoAtTopRepData

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private lemma idealIdentity_108 (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L))
    (h : w'.asIdeal.under (𝓞 K) = w.asIdeal) :
    Ideal.absNorm w'.asIdeal = Ideal.absNorm w.asIdeal ^ w'.asIdeal.inertiaDeg (𝓞 K) := by
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨h.symm⟩
  exact (Ideal.absNorm_pow_inertiaDeg w.asIdeal w'.asIdeal).symm

private lemma normalizedLogAbsEqAsIdeal {L'' : Type} [Field L''] [NumberField L''] [Algebra L L'']
    [Algebra K L''] [IsScalarTower K L L''] (w : HeightOneSpectrum (𝓞 K))
    (w' : HeightOneSpectrum (𝓞 L)) (h : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    (w'' : HeightOneSpectrum (𝓞 L'')) (c : L'') :
    normalizedLogAbs w' w'' c = ((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) :
      ℝ) * normalizedLogAbs w w'' c := by
  have hf : 0 < w'.asIdeal.inertiaDeg (𝓞 K) := Ideal.inertiaDeg_pos w'.asIdeal (𝓞 K)
  have hN : (Ideal.absNorm w'.asIdeal : L) =
      algebraMap K L (Ideal.absNorm w.asIdeal : K) ^ w'.asIdeal.inertiaDeg (𝓞 K) := by
    rw [idealIdentity_108 w w' h, map_natCast, Nat.cast_pow]
  have h₁ : placeOrder w' (Ideal.absNorm w'.asIdeal : L) =
      w'.asIdeal.inertiaDeg (𝓞 K) * ((w'.asIdeal.ramificationIdx (𝓞 K) : ℤ) *
        placeOrder w (Ideal.absNorm w.asIdeal : K)) := by
    rw [hN, placeOrderIdentity_6, placeOrderIdentity_4 w w' h]
  have h₂ : placeOrder w'' (algebraMap L L'' (Ideal.absNorm w'.asIdeal : L)) =
      w'.asIdeal.inertiaDeg (𝓞 K) * placeOrder w'' (algebraMap K L'' (Ideal.absNorm w.asIdeal : K)) := by
    rw [hN, map_pow, placeOrderIdentity_6, ← IsScalarTower.algebraMap_apply]
  have h₃ : Real.log (Ideal.absNorm w'.asIdeal) =
      w'.asIdeal.inertiaDeg (𝓞 K) * Real.log (Ideal.absNorm w.asIdeal) := by
    rw [idealIdentity_108 w w' h, Nat.cast_pow, Real.log_pow]
  simp only [normalizedLogAbs, h₁, h₂, h₃]
  push_cast
  have hf' : (w'.asIdeal.inertiaDeg (𝓞 K) : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
  rcases eq_or_ne (placeOrder w'' (Ideal.absNorm w.asIdeal : L'') : ℝ) 0 with h0 | h0
  · simp [h0]
  · field_simp

section Datum

private def eReal_7 {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {g : ℕ}
    (m : TopFormModel F E g) (v : HeightOneSpectrum (𝓞 F)) (L' K' : Type) [Field L'] [NumberField L']
    [Algebra F L'] [Field K'] [Algebra F K'] [Algebra L' K'] [Algebra E K']
    (v' : HeightOneSpectrum (𝓞 L')) : EReal :=
  ⨆ (O : ValuationSubring K') (_ : ∀ c : L', algebraMap L' K' c ∈ O ↔ v'.valuation L' c ≤ 1)
    (_ : ∀ a : K', ∃ k : ℕ, algebraMap F K' ((Ideal.absNorm v.asIdeal : F) ^ k) * a ∈ O),
    sInf ((fun t : ℝ => (t : EReal)) '' m.inLogLatticeAlgebraMap v v' O)

variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {g : ℕ}

private lemma eRealBound_2 (m : TopFormModel F E g) (v : HeightOneSpectrum (𝓞 F))
    {L' K' : Type} [Field L'] [NumberField L'] [Algebra F L'] [Field K'] [Algebra F K'] [Algebra L' K']
    [Algebra E K'] [IsScalarTower F L' K'] [IsScalarTower F E K'] (v' : HeightOneSpectrum (𝓞 L'))
    (h₁ : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom F E K')
      (IsScalarTower.toAlgHom F L' K')))
    (h₂ : IntermediateField.adjoin L' (Set.range (algebraMap E K')) = ⊤) (h₃ : IsAbovePlace v v') :
    m.eReal_2 v ≤ eReal_7 m v L' K' v' :=
  iInf_le_of_le L' <| iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le K' <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <| iInf_le_of_le v' <|
    iInf_le_of_le h₁ <| iInf_le_of_le h₂ <| iInf_le_of_le h₃ le_rfl

private lemma xBound_25 (m : TopFormModel F E g) (v : HeightOneSpectrum (𝓞 F)) (x : EReal)
    (h : ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra F L'] (K' : Type) [Field K'] [Algebra F K']
      [Algebra L' K'] [Algebra E K'] [IsScalarTower F L' K'] [IsScalarTower F E K']
      (v' : HeightOneSpectrum (𝓞 L')),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom F E K')
        (IsScalarTower.toAlgHom F L' K')) →
      IntermediateField.adjoin L' (Set.range (algebraMap E K')) = ⊤ → IsAbovePlace v v' →
      x ≤ eReal_7 m v L' K' v') :
    x ≤ m.eReal_2 v :=
  le_iInf fun L' => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun K' =>
    le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ =>
    le_iInf fun _ => le_iInf fun v' => le_iInf fun h₁ => le_iInf fun h₂ => le_iInf fun h₃ =>
    h L' K' v' h₁ h₂ h₃

end Datum

section BaseChange

variable {E E' : Type} [Field E] [Algebra K E] [Field E'] [Algebra L E'] {g : ℕ}

private lemma asIdealPos (w' : HeightOneSpectrum (𝓞 L)) :
    0 < ((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) := by
  have := Ideal.ramificationIdx_pos w'.asIdeal (𝓞 K)
  have := Ideal.inertiaDeg_pos w'.asIdeal (𝓞 K)
  positivity

private lemma letIL (φ : E →+* E') (m : TopFormModel K E g) (m' : TopFormModel L E' g)
    (hcoord : ∀ j, (m'.coord j : E') = φ (m.coord j)) (hcoeff : (m'.coeff : E') = φ m.coeff)
    (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    {L'' K'' : Type} [Field L''] [NumberField L''] [Algebra L L''] [Field K''] [Algebra L K'']
    [Algebra L'' K''] [Algebra E' K''] [IsScalarTower L L'' K''] (w'' : HeightOneSpectrum (𝓞 L'')) :
    letI : Algebra K L'' := ((algebraMap L L'').comp (algebraMap K L)).toAlgebra
    letI : Algebra K K'' := ((algebraMap L K'').comp (algebraMap K L)).toAlgebra
    letI : Algebra E K'' := ((algebraMap E' K'').comp φ).toAlgebra
    eReal_7 m' w' L'' K'' w'' = ((w'.asIdeal.ramificationIdx (𝓞 K) *
      w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) * eReal_7 m w L'' K'' w'' := by
  let : Algebra K L'' := ((algebraMap L L'').comp (algebraMap K L)).toAlgebra
  let : Algebra K K'' := ((algebraMap L K'').comp (algebraMap K L)).toAlgebra
  let : Algebra E K'' := ((algebraMap E' K'').comp φ).toAlgebra
  have : IsScalarTower K L L'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hr := asIdealPos (K := K) w'
  rw [← eRealIdentity_4 _ hr]
  have hK (x : K) : algebraMap K K'' x = algebraMap L K'' (algebraMap K L x) := rfl
  have hN : (Ideal.absNorm w'.asIdeal : L) =
      algebraMap K L (Ideal.absNorm w.asIdeal : K) ^ w'.asIdeal.inertiaDeg (𝓞 K) := by
    rw [idealIdentity_108 w w' hw, map_natCast, Nat.cast_pow]
  have hform : m'.algebraMapCoeff L'' K'' = m.algebraMapCoeff L'' K'' := by
    simp only [TopFormModel.algebraMapCoeff, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, hcoord, hcoeff]
  simp only [eReal_7]
  rw [OrderIso.map_iSup]
  refine iSup_congr fun O => ?_
  rw [OrderIso.map_iSup]
  refine iSup_congr fun h₁ => ?_
  have hNO : algebraMap K K'' (Ideal.absNorm w.asIdeal : K) ∈ O := by
    rw [hK, IsScalarTower.algebraMap_apply L L'' K'', map_natCast, map_natCast, h₁,
      ← map_natCast (algebraMap (𝓞 L'') L''), HeightOneSpectrum.valuation_of_algebraMap]
    exact w''.intValuation_le_one _
  have hpowImpl (k : ℕ) : algebraMap L K'' ((Ideal.absNorm w'.asIdeal : L) ^ k) =
      algebraMap K K'' ((Ideal.absNorm w.asIdeal : K) ^ (w'.asIdeal.inertiaDeg (𝓞 K) * k)) := by
    rw [hN, hK, map_pow, map_pow, map_pow, map_pow, pow_mul]
  rw [OrderIso.map_iSup]
  refine iSup_congr_Prop ⟨fun h a => ?_, fun h a => ?_⟩ fun h₂ => ?_
  · obtain ⟨k, hk⟩ := h a
    exact ⟨w'.asIdeal.inertiaDeg (𝓞 K) * k, by rw [← hpowImpl]; exact hk⟩
  · obtain ⟨k, hk⟩ := h a
    refine ⟨k, ?_⟩
    rw [hpowImpl]
    have hf := Ideal.inertiaDeg_pos w'.asIdeal (𝓞 K)
    obtain ⟨f, hf'⟩ : ∃ f, w'.asIdeal.inertiaDeg (𝓞 K) = f + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hf).symm⟩
    rw [hf', add_mul, one_mul, pow_add, map_mul, mul_assoc]
    exact O.mul_mem _ _ (by rw [map_pow]; exact pow_mem hNO _) hk
  · rw [OrderIso.map_sInf, ← sInf_image]
    simp only [Set.image_image]
    congr 1
    ext x
    simp only [TopFormModel.inLogLatticeAlgebraMap, hform, Set.mem_image, Set.mem_ofPred_eq, eRealIdentity_4]
    constructor
    · rintro ⟨t, ⟨c, hc, hl, rfl⟩, rfl⟩
      exact ⟨normalizedLogAbs w w'' c, ⟨c, hc, hl, rfl⟩, by rw [normalizedLogAbsEqAsIdeal w w' hw,
        EReal.coe_mul]⟩
    · rintro ⟨t, ⟨c, hc, hl, rfl⟩, rfl⟩
      exact ⟨normalizedLogAbs w' w'' c, ⟨c, hc, hl, rfl⟩, by rw [normalizedLogAbsEqAsIdeal w w' hw,
        EReal.coe_mul]⟩

end BaseChange

section Restrict

variable {E E' : Type} [Field E] [Algebra K E] [Field E'] [Algebra L E']

private lemma isAbovePlaceW {L'' : Type} [Field L''] [NumberField L''] [Algebra L L'']
    [Algebra K L''] [IsScalarTower K L L''] (w : HeightOneSpectrum (𝓞 K))
    (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    (w'' : HeightOneSpectrum (𝓞 L'')) (h : IsAbovePlace w' w'') : IsAbovePlace w w'' := by
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw.symm⟩
  intro c
  rw [IsScalarTower.algebraMap_apply K L L'', h, ← HeightOneSpectrum.valuation_liesOver L w w' c]
  exact pow_lt_one_iff (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)

omit [NumberField K] [NumberField L] in
private lemma intermediateFieldEqTop_6 (φ : E →+* E')
    (hφ : IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ)
    {L'' K'' : Type} [Field L''] [Algebra L L''] [Field K''] [Algebra L K''] [Algebra L'' K'']
    [Algebra E' K''] [IsScalarTower L L'' K''] [IsScalarTower L E' K'']
    (h : IntermediateField.adjoin L'' (Set.range (algebraMap E' K'')) = ⊤) :
    IntermediateField.adjoin L'' (Set.range ((algebraMap E' K'').comp φ)) = ⊤ := by
  set A := IntermediateField.adjoin L'' (Set.range ((algebraMap E' K'').comp φ))
  have hsub : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) ≤
      A.toSubfield.comap (algebraMap E' K'') := by
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨l, rfl⟩
      change algebraMap E' K'' (algebraMap L E' l) ∈ A
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply L L'' K'']
      exact A.algebraMap_mem _
    · rintro _ ⟨x, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
  rw [hφ.2.2] at hsub
  refine eq_top_iff.mpr (h ▸ IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ ⟨y, rfl⟩
  exact hsub (Set.mem_univ y)

end Restrict

section DerivationPlaceCondition_2

variable {E E' : Type} [Field E] [Algebra K E] [Field E'] [Algebra L E'] {g : ℕ}

private lemma eRealBound_4 (m : TopFormModel K E g) (w : HeightOneSpectrum (𝓞 K))
    {L'' K'' F carrierInProof_32 : Type} [Field L''] [NumberField L''] [Algebra K L''] [Field K''] [Algebra K K'']
    [Algebra L'' K''] [Algebra E K''] [Field F] [NumberField F] [Algebra K F] [Field carrierInProof_32]
    [Algebra K carrierInProof_32] [Algebra F carrierInProof_32] [Algebra E carrierInProof_32] [IsScalarTower K L'' K''] [IsScalarTower K E K'']
    [IsScalarTower K F carrierInProof_32] [IsScalarTower K E carrierInProof_32]
    (w'' : HeightOneSpectrum (𝓞 L'')) (w''' : HeightOneSpectrum (𝓞 F)) (ι : L'' →+* F) (κ : K'' →+* carrierInProof_32)
    (hι : ∀ x : K, ι (algebraMap K L'' x) = algebraMap K F x)
    (algebraMapK : ∀ x : E, κ (algebraMap E K'' x) = algebraMap E carrierInProof_32 x)
    (lAlgebraMap : ∀ x : L'', κ (algebraMap L'' K'' x) = algebraMap F carrierInProof_32 (ι x))
    (e₀ : ℕ) (he₀ : 0 < e₀) (hordImpl : ∀ c : L'', placeOrder w''' (ι c) = e₀ * placeOrder w'' c) :
    eReal_7 m w F carrierInProof_32 w''' ≤ eReal_7 m w L'' K'' w'' := by
  have hbEq_2 : (e₀ : ℝ) ≠ 0 := by exact_mod_cast he₀.ne'
  have hvalImpl (c : L'') : w'''.valuation F (ι c) ≤ 1 ↔ w''.valuation L'' c ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have h1 : w''.valuation L'' c ≠ 0 := by simpa using hc
    have h2 : w'''.valuation F (ι c) ≠ 0 := by simpa using hc
    have := hordImpl c
    simp only [placeOrder] at this
    rw [← WithZero.log_le_log h1 one_ne_zero, ← WithZero.log_le_log h2 one_ne_zero]
    have he : (0 : ℤ) < e₀ := by exact_mod_cast he₀
    constructor <;> intro h <;> simp only [WithZero.log_one] at h ⊢ <;> nlinarith
  have hAlgebraMapIdentity_48 (x : K) : κ (algebraMap K K'' x) = algebraMap K carrierInProof_32 x := by
    rw [IsScalarTower.algebraMap_apply K L'' K'', lAlgebraMap, hι, ← IsScalarTower.algebraMap_apply]
  have hLEqNormalizedLogAbs (c : L'') : normalizedLogAbs w w''' (ι c) = normalizedLogAbs w w'' c := by
    simp only [normalizedLogAbs, ← hι, hordImpl]
    push_cast
    rw [mul_assoc, mul_div_mul_left _ _ hbEq_2]
  let : Algebra L'' F := ι.toAlgebra
  let : Algebra K'' carrierInProof_32 := κ.toAlgebra
  let : Algebra L'' carrierInProof_32 := ((algebraMap F carrierInProof_32).comp ι).toAlgebra
  have : IsScalarTower L'' K'' carrierInProof_32 := IsScalarTower.of_algebraMap_eq fun x => (lAlgebraMap x).symm
  have : IsScalarTower L'' F carrierInProof_32 := IsScalarTower.of_algebraMap_eq fun x => rfl
  let TrdegOverCondition : Ω[K''⁄L''] →ₗ[K''] Ω[carrierInProof_32⁄F] := KaehlerDifferential.map L'' F K'' carrierInProof_32
  let Ψ : ⋀[K'']^g Ω[K''⁄L''] →ₗ[K''] ⋀[carrierInProof_32]^g Ω[carrierInProof_32⁄F] :=
    exteriorPower.alternatingMapLinearEquiv
      { ((exteriorPower.ιMulti carrierInProof_32 g).toMultilinearMap.restrictScalars K'').compLinearMap
          fun _ => TrdegOverCondition with
        map_eq_zero_of_eq' := fun v i j hvImpl hij =>
          (exteriorPower.ιMulti carrierInProof_32 g).map_eq_zero_of_eq (fun k => TrdegOverCondition (v k)) (congrArg TrdegOverCondition hvImpl) hij }
  have hΨ (v : Fin g → Ω[K''⁄L'']) :
      Ψ (exteriorPower.ιMulti K'' g v) = exteriorPower.ιMulti carrierInProof_32 g (fun i => TrdegOverCondition (v i)) := by
    simp only [Ψ, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    rfl
  have hMaxBound_2 (x : K'') : TrdegOverCondition (KaehlerDifferential.D L'' K'' x) = KaehlerDifferential.D F carrierInProof_32 (κ x) :=
    KaehlerDifferential.map_D L'' F K'' carrierInProof_32 x
  have hsmulImpl (a : K'') (y : ⋀[carrierInProof_32]^g Ω[carrierInProof_32⁄F]) : a • y = κ a • y :=
    (algebraMap_smul carrierInProof_32 a y).symm
  have hform : Ψ (m.algebraMapCoeff L'' K'') = m.algebraMapCoeff F carrierInProof_32 := by
    simp only [TopFormModel.algebraMapCoeff, map_smul, hΨ, hMaxBound_2, algebraMapK, hsmulImpl]
  have submoduleSpanInProof_52 (O : ValuationSubring carrierInProof_32) (c : L'')
      (h : InLogLattice (O.comap κ) (algebraMap L'' K'' c) (m.algebraMapCoeff L'' K'')) :
      InLogLattice O (algebraMap F carrierInProof_32 (ι c)) (m.algebraMapCoeff F carrierInProof_32) := by
    obtain ⟨n, a, u, ha, hω⟩ := h
    refine ⟨n, fun j => κ (a j), fun j i => Units.map κ.toMonoidHom (u j i), fun j => ha j, ?_⟩
    rw [← hform, hω, map_smul, hsmulImpl, lAlgebraMap, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hsmulImpl, hΨ]
    congr 2
    funext i
    rw [map_smul, hMaxBound_2, ← algebraMap_smul carrierInProof_32, map_inv₀]
    rfl
  simp only [eReal_7]
  refine iSup_le fun O => iSup_le fun withBoundary_2 => iSup_le fun withBoundary_3 => ?_
  have p₁ : ∀ c : L'', algebraMap L'' K'' c ∈ O.comap κ ↔ w''.valuation L'' c ≤ 1 := fun c => by
    rw [ValuationSubring.mem_comap, lAlgebraMap, withBoundary_2, hvalImpl]
  have p₂ : ∀ a : K'', ∃ k : ℕ,
      algebraMap K K'' ((Ideal.absNorm w.asIdeal : K) ^ k) * a ∈ O.comap κ := fun a => by
    obtain ⟨k, hk⟩ := withBoundary_3 (κ a)
    exact ⟨k, by rw [ValuationSubring.mem_comap, map_mul, hAlgebraMapIdentity_48]; exact hk⟩
  refine le_iSup_of_le (O.comap κ) (le_iSup_of_le p₁ (le_iSup_of_le p₂ (sInf_le_sInf ?_)))
  rintro _ ⟨t, ⟨c, hc, hl, rfl⟩, rfl⟩
  exact ⟨normalizedLogAbs w w''' (ι c), ⟨ι c, (map_ne_zero ι).mpr hc, submoduleSpanInProof_52 O c hl, rfl⟩,
    by rw [hLEqNormalizedLogAbs]⟩


private lemma injectiveEqIsAbovePlace_2 (φ : E →+* E')
    (hφ : IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ)
    (hK : ∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E))
    (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    {L'' K'' : Type} [Field L''] [NumberField L''] [Algebra K L''] [Field K''] [Algebra K K'']
    [Algebra L'' K''] [Algebra E K''] [IsScalarTower K L'' K''] [IsScalarTower K E K'']
    (w'' : HeightOneSpectrum (𝓞 L''))
    (h₂ : IntermediateField.adjoin L'' (Set.range (algebraMap E K'')) = ⊤) (h₃ : IsAbovePlace w w'') :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra L F) (carrierInProof_32 : Type) (_ : Field carrierInProof_32)
      (_ : Algebra L carrierInProof_32) (_ : Algebra F carrierInProof_32) (_ : Algebra E' carrierInProof_32) (_ : IsScalarTower L F carrierInProof_32)
      (_ : IsScalarTower L E' carrierInProof_32) (w''' : HeightOneSpectrum (𝓞 F)) (ι : L'' →+* F) (κ : K'' →+* carrierInProof_32)
      (e₀ : ℕ),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L E' carrierInProof_32)
        (IsScalarTower.toAlgHom L F carrierInProof_32)) ∧
      IntermediateField.adjoin F (Set.range (algebraMap E' carrierInProof_32)) = ⊤ ∧ IsAbovePlace w' w''' ∧
      (∀ x : K, ι (algebraMap K L'' x) = algebraMap L F (algebraMap K L x)) ∧
      (∀ x : E, κ (algebraMap E K'' x) = algebraMap E' carrierInProof_32 (φ x)) ∧
      (∀ x : L'', κ (algebraMap L'' K'' x) = algebraMap F carrierInProof_32 (ι x)) ∧
      0 < e₀ ∧ ∀ c : L'', placeOrder w''' (ι c) = e₀ * placeOrder w'' c := by
  obtain ⟨F, _, _, ι, ι₂, w''', e₀, hι, hab, he₀, hordImpl⟩ := algebraMapEqPlaceOrder w w' hw w'' h₃
  letI : Algebra L F := ι₂.toAlgebra
  obtain ⟨carrierInProof_32, _, _, _, _, _, _, κ, hi, ha, algebraMapK, lAlgebraMap⟩ := letIInProof_3 φ hφ hK h₂ ι ι₂ hι
  exact ⟨F, _, _, _, carrierInProof_32, _, _, _, _, _, _, w''', ι, κ, e₀, hi, ha, hab, hι, algebraMapK, lAlgebraMap, he₀, hordImpl⟩

private lemma injectiveEqIsAbovePlace (φ : E →+* E')
    (hφ : IsCompositum (algebraMap K L) (algebraMap K E) (algebraMap L E') φ)
    (hK : ∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E))
    (m : TopFormModel K E g) (m' : TopFormModel L E' g)
    (hcoord : ∀ j, (m'.coord j : E') = φ (m.coord j)) (hcoeff : (m'.coeff : E') = φ m.coeff)
    (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    {L'' K'' : Type} [Field L''] [NumberField L''] [Algebra K L''] [Field K''] [Algebra K K'']
    [Algebra L'' K''] [Algebra E K''] [IsScalarTower K L'' K''] [IsScalarTower K E K'']
    (w'' : HeightOneSpectrum (𝓞 L''))
    (h₂ : IntermediateField.adjoin L'' (Set.range (algebraMap E K'')) = ⊤) (h₃ : IsAbovePlace w w'') :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra L F) (carrierInProof_32 : Type) (_ : Field carrierInProof_32)
      (_ : Algebra L carrierInProof_32) (_ : Algebra F carrierInProof_32) (_ : Algebra E' carrierInProof_32) (_ : IsScalarTower L F carrierInProof_32)
      (_ : IsScalarTower L E' carrierInProof_32) (w''' : HeightOneSpectrum (𝓞 F)),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L E' carrierInProof_32)
        (IsScalarTower.toAlgHom L F carrierInProof_32)) ∧
      IntermediateField.adjoin F (Set.range (algebraMap E' carrierInProof_32)) = ⊤ ∧ IsAbovePlace w' w''' ∧
      eReal_7 m' w' F carrierInProof_32 w''' ≤ ((w'.asIdeal.ramificationIdx (𝓞 K) *
        w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) * eReal_7 m w L'' K'' w'' := by
  obtain ⟨F, _, _, _, carrierInProof_32, _, _, _, _, _, _, w''', ι, κ, e₀, hi, ha, hab, hι, algebraMapK, lAlgebraMap, he₀, hordImpl⟩ :=
    injectiveEqIsAbovePlace_2 φ hφ hK w w' hw w'' h₂ h₃
  refine ⟨F, _, _, _, carrierInProof_32, _, _, _, _, _, _, w''', hi, ha, hab, ?_⟩
  let : Algebra K F := ((algebraMap L F).comp (algebraMap K L)).toAlgebra
  let : Algebra K carrierInProof_32 := ((algebraMap L carrierInProof_32).comp (algebraMap K L)).toAlgebra
  let : Algebra E carrierInProof_32 := ((algebraMap E' carrierInProof_32).comp φ).toAlgebra
  have : IsScalarTower K F carrierInProof_32 := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap L carrierInProof_32 (algebraMap K L x) = _
    rw [IsScalarTower.algebraMap_apply L F carrierInProof_32]
    rfl
  have : IsScalarTower K E carrierInProof_32 := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap L carrierInProof_32 (algebraMap K L x) = algebraMap E' carrierInProof_32 (φ (algebraMap K E x))
    rw [IsScalarTower.algebraMap_apply L E' carrierInProof_32, ← RingHom.comp_apply φ, hφ.1, RingHom.comp_apply]
  have hr := asIdealPos (K := K) w'
  rw [letIL φ m m' hcoord hcoeff w w' hw w''']
  exact (eReal_8 _ hr).monotone (eRealBound_4 m w w'' w''' ι κ hι algebraMapK lAlgebraMap e₀ he₀ hordImpl)

end DerivationPlaceCondition_2

theorem hcoordHcoeff : NumberFieldIsCompositumCondition_3 := by
  intro g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hK m m' _ _ hcoord hcoeff w w' hw
  have hr := asIdealPos (K := K) w'
  rw [← eRealIdentity_4 _ hr]
  apply le_antisymm
  · rw [← OrderIso.symm_apply_le]
    refine xBound_25 m w _ fun L'' _ _ _ K'' _ _ _ _ _ _ w'' _ h₂ h₃ => ?_
    obtain ⟨F, _, _, _, carrierInProof_32, _, _, _, _, _, _, w''', hi, ha, hab, hle⟩ :=
      injectiveEqIsAbovePlace φ hφ hK m m' hcoord hcoeff w w' hw w'' h₂ h₃
    rw [OrderIso.symm_apply_le, eRealIdentity_4]
    exact (eRealBound_2 m' w' w''' hi ha hab).trans hle
  · refine xBound_25 m' w' _ fun L'' _ _ _ K'' _ _ _ _ _ _ w'' h₁ h₂ h₃ => ?_
    let : Algebra K L'' := ((algebraMap L L'').comp (algebraMap K L)).toAlgebra
    let : Algebra K K'' := ((algebraMap L K'').comp (algebraMap K L)).toAlgebra
    let : Algebra E K'' := ((algebraMap E' K'').comp φ).toAlgebra
    have : IsScalarTower K L L'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower K L'' K'' := IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap L K'' (algebraMap K L x) = _
      rw [IsScalarTower.algebraMap_apply L L'' K'']
      rfl
    have : IsScalarTower K E K'' := IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap L K'' (algebraMap K L x) = algebraMap E' K'' (φ (algebraMap K E x))
      rw [IsScalarTower.algebraMap_apply L E' K'', ← RingHom.comp_apply φ, hφ.1, RingHom.comp_apply]
    have : FiniteDimensional K L'' := Module.Finite.of_restrictScalars_finite ℚ K L''
    have hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K E K'')
        (IsScalarTower.toAlgHom K L'' K'')) :=
      injectiveInProof_31 (isFieldTensorProduct hK) (AlgHom.toRingHom _)
    rw [letIL φ m m' hcoord hcoeff w w' hw w'', ← eRealIdentity_4 _ hr]
    exact (eReal_8 _ hr).monotone (eRealBound_2 m w w'' hinj
      (intermediateFieldEqTop_6 φ hφ h₂) (isAbovePlaceW w w' hw w'' h₃))

end Arithmetic.AbelianHeights
