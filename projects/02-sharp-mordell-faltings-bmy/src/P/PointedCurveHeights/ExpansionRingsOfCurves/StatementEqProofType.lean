import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace atlasCover_2

open IsLocalRing Polynomial


theorem transfer {M : ModelInProof} {W W' : ValuationSubring M.K} {c c' : Subalgebra M.O M.K × M.K}
    (hc : c ∈ M.valuationConditionIff) (hc' : c' ∈ M.valuationConditionIff) (hW : (c.1 : Set M.K) ⊆ W)
    (hW' : (c.1 : Set M.K) ⊆ W') (hValuationIff : ∀ b ∈ c.1, W.valuation b < 1 ↔ W'.valuation b < 1)
    (h' : (c'.1 : Set M.K) ⊆ W') (y : M.K) (hy : y ∈ c'.1) :
    y ∈ W ∧ (W.valuation y = 1 ↔ W'.valuation y = 1) := by
  obtain ⟨s, hs, hs1, hsy⟩ := M.atlas.separated W' c hc c' hc' hW' h' y hy
  have hsWImpl : W.valuation s = 1 := by
    rcases ((W.valuation_le_one_iff s).2 (hW hs)).lt_or_eq with h | h
    · exact absurd ((hValuationIff s hs).1 h) (by rw [hs1]; exact lt_irrefl 1)
    · exact h
  have hValuationEqValuationLeOneIff_5 : W.valuation (s * y) ≤ 1 := (W.valuation_le_one_iff _).2 (hW hsy)
  rw [map_mul, hsWImpl, one_mul] at hValuationEqValuationLeOneIff_5
  have hy' : W'.valuation y ≤ 1 := (W'.valuation_le_one_iff _).2 (h' hy)
  have key := hValuationIff (s * y) hsy
  rw [map_mul, map_mul, hsWImpl, hs1, one_mul, one_mul] at key
  refine ⟨(W.valuation_le_one_iff _).1 hValuationEqValuationLeOneIff_5, ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · rcases hy'.lt_or_eq with h2 | h2
    · exact absurd (key.2 h2) (by rw [h1]; exact lt_irrefl 1)
    · exact h2
  · rcases hValuationEqValuationLeOneIff_5.lt_or_eq with h2 | h2
    · exact absurd (key.1 h2) (by rw [h1]; exact lt_irrefl 1)
    · exact h2

theorem uLeToSubring {M : ModelInProof} {Γ : ModelValuationSubringFieldAdjoinData M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    (hA : ValuationSubringAbsoluteValueData Γ Q A) {W W' : ValuationSubring M.K} (dominatesInProof_6 : DominatesImpl W' (A : Set M.K))
    {c : Subalgebra M.O M.K × M.K} (hc : c ∈ M.valuationConditionIff) (hW : (c.1 : Set M.K) ⊆ W)
    (hW' : (c.1 : Set M.K) ⊆ W') (hValuationIff : ∀ b ∈ c.1, W.valuation b < 1 ↔ W'.valuation b < 1) :
    DominatesImpl W (A : Set M.K) := by
  obtain ⟨c', hc', hle, hloc⟩ := hA.chartImpl
  have h' : (c'.1 : Set M.K) ⊆ W' := fun y hy => dominatesInProof_6.1 (hle hy)
  have hT := transfer hc hc' hW hW' hValuationIff h'
  have key : ∀ f ∈ A, W.valuation f ≤ 1 ∧ (W.valuation f = 1 → W'.valuation f = 1) := by
    intro f hf
    obtain ⟨s, hs, hs0, hLeSupRightIdentity, hsfImpl⟩ := hloc f hf
    have hs1' : W'.valuation s = 1 :=
      (W'.valuation_eq_one_iff ⟨s, dominatesInProof_6.1 (hle hs)⟩).1
        (IsUnit.of_mul_eq_one ⟨s⁻¹, dominatesInProof_6.1 hLeSupRightIdentity⟩ (Subtype.ext (by simp [hs0])))
    have hValuationEqHs1 : W.valuation s = 1 := (hT s hs).2.2 hs1'
    obtain ⟨hObj_3, hLocalSubring⟩ := hT (s * f) hsfImpl
    have hvf : W.valuation (s * f) = W.valuation f := by rw [map_mul, hValuationEqHs1, one_mul]
    have hPolynomialIdentity_37 : W'.valuation (s * f) = W'.valuation f := by rw [map_mul, hs1', one_mul]
    refine ⟨?_, fun h1 => ?_⟩
    · rw [← hvf]; exact (W.valuation_le_one_iff _).2 hObj_3
    · rw [← hPolynomialIdentity_37]; exact hLocalSubring.1 (by rw [hvf]; exact h1)
  exact ⟨fun f hf => (W.valuation_le_one_iff f).1 (key f hf).1,
    fun f hf h1 => dominatesInProof_6.2 f hf ((key f hf).2 h1)⟩


theorem rangeNonneg {M : ModelInProof} (B : Subalgebra M.O M.K) (p : Ideal B)
    (hp : p ∈ (Ideal.map (algebraMap M.O B) (maximalIdeal M.O)).minimalPrimes) (z : B)
    (het : (aeval z : M.O[X] →ₐ[M.O] B).toRingHom.Etale)
    (h : M.O[X]) (hh : aeval z h ∈ p) (n : ℕ) : h.coeff n ∈ maximalIdeal M.O := by
  let _ : Algebra M.O[X] B := (aeval z : M.O[X] →ₐ[M.O] B).toRingHom.toAlgebra
  have : Module.Flat M.O[X] B := (RingHom.Etale.iff_flat_and_formallyUnramified.1 het).1
  have : Algebra.HasGoingDown M.O[X] B := Algebra.HasGoingDown.of_flat
  have : (Ideal.map (C : M.O →+* M.O[X]) (maximalIdeal M.O)).IsPrime :=
    Ideal.isPrime_map_C_of_isPrime
  have : p.IsPrime := hp.1.1
  have arithmeticSubmoduleMatrix_87 : ∀ a, algebraMap M.O[X] B (C a) = algebraMap M.O B a := fun a => aeval_C z a
  have hle : Ideal.map (C : M.O →+* M.O[X]) (maximalIdeal M.O) ≤ p.under M.O[X] := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    show algebraMap M.O[X] B (C a) ∈ p
    rw [arithmeticSubmoduleMatrix_87]
    exact hp.1.2 (Ideal.mem_map_of_mem _ ha)
  have heq : Ideal.map (C : M.O →+* M.O[X]) (maximalIdeal M.O) = p.under M.O[X] := by
    by_contra hNeInProof
    obtain ⟨P, hPp, hP, hlo⟩ :=
      Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt p (lt_of_le_of_ne hle hNeInProof)
    have hIP : Ideal.map (algebraMap M.O B) (maximalIdeal M.O) ≤ P := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      have h1 : C a ∈ P.under M.O[X] := by
        rw [← hlo.over]; exact Ideal.mem_map_of_mem _ ha
      show algebraMap M.O B a ∈ P
      rw [← arithmeticSubmoduleMatrix_87]; exact h1
    have hpP : p ≤ P := hp.2 ⟨hP, hIP⟩ hPp
    apply hNeInProof
    rw [hlo.over, le_antisymm hPp hpP]
  have : h ∈ p.under M.O[X] := hh
  rw [← heq] at this
  exact Ideal.mem_map_C_iff.1 this n

theorem overLtOne {K : Type} [Field K] (A : Subring K) (p : Ideal A) [p.IsPrime] :
    ∃ V' : ValuationSubring K, (∀ y ∈ A, y ∈ V') ∧ ∀ y : A, V'.valuation y.1 < 1 ↔ y ∈ p := by
  obtain ⟨V', hle, hloc⟩ := (LocalSubring.ofPrime A p).exists_le_valuationSubring
  have hB : ∀ y ∈ A, y ∈ V' := fun y hy => hle (LocalSubring.le_ofPrime A p hy)
  refine ⟨V', hB, fun y => ?_⟩
  rw [← not_iff_not]
  have h1 : ¬ V'.valuation y.1 < 1 ↔ IsUnit (⟨y.1, hB _ y.2⟩ : V') := by
    rw [V'.valuation_eq_one_iff]
    exact ⟨fun h => le_antisymm (V'.valuation_le_one _) (not_lt.1 h), fun h => by
      rw [show V'.valuation y.1 = 1 from h]; exact lt_irrefl 1⟩
  rw [h1, ← Ideal.mem_primeCompl_iff,
    ← IsLocalization.AtPrime.isUnit_to_map_iff (LocalSubring.ofPrime A p).toSubring p y]
  constructor
  · intro hu
    exact hloc.map_nonunit _ hu
  · intro hu
    exact hu.map (Subring.inclusion hle)

def statement_eq_proof_type {R K : Type} [CommRing R] [Field K] [Algebra R K] (B : Subalgebra R K) :
    B.toSubring →+* B := RingHom.id B

theorem yMemP (M : ModelInProof) (c : Subalgebra M.O M.K × M.K) (hc : c ∈ M.valuationConditionIff)
    (p : Ideal c.1) (hp : p ∈ (Ideal.map (algebraMap M.O c.1) (maximalIdeal M.O)).minimalPrimes) :
    ∃ Γ' : ModelValuationSubringFieldAdjoinData M, (∀ y ∈ c.1, y ∈ Γ'.V) ∧ ∀ y : c.1, Γ'.V.valuation y.1 < 1 → y ∈ p := by
  obtain ⟨_, hz, het⟩ := M.atlas.chartImpl c hc
  have : p.IsPrime := hp.1.1
  have : (p.comap (statement_eq_proof_type c.1)).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨V', hB, hvalImpl⟩ := overLtOne c.1.toSubring (p.comap (statement_eq_proof_type c.1))
  have hval' : ∀ y : c.1, V'.valuation y.1 < 1 ↔ y ∈ p := fun y => hvalImpl y
  let φ : M.O →+* V' :=
    (algebraMap M.O M.K).codRestrict V' (fun a => hB _ (c.1.algebraMap_mem a))
  have hφ : IsLocalHom φ := ⟨fun a ha => by
    by_contra hna
    have hp' : algebraMap M.O c.1 a ∈ p :=
      hp.1.2 (Ideal.mem_map_of_mem _ ((mem_maximalIdeal a).2 hna))
    have h1 := (hval' (algebraMap M.O c.1 a)).2 hp'
    have h2 := (V'.valuation_eq_one_iff (φ a)).1 ha
    exact absurd h2 (ne_of_lt h1)⟩
  let _ : Algebra M.AlgebraicClosureMvPolynomialCarrier (ResidueField V') := (ResidueField.map φ).toAlgebra
  let x : V' := ⟨c.2, hB _ hz⟩
  have htrans : Transcendental M.AlgebraicClosureMvPolynomialCarrier (residue V' x) := by
    rintro ⟨q, hq0Impl, hq⟩
    obtain ⟨h, rfl⟩ := Polynomial.map_surjective (residue M.O) residue_surjective q
    let ι : c.1 →+* V' := (c.1.val.toRingHom).codRestrict V' (fun y => hB _ y.2)
    have e : ((aeval (residue V' x)).toRingHom.comp (mapRingHom (residue M.O)) :
        M.O[X] →+* ResidueField V') =
        (residue V').comp (ι.comp (aeval (⟨c.2, hz⟩ : c.1)).toRingHom) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · show aeval (residue V' x) (Polynomial.map (residue M.O) (C a)) =
          residue V' (ι (aeval (⟨c.2, hz⟩ : c.1) (C a)))
        rw [Polynomial.map_C, aeval_C, aeval_C]
        show ResidueField.map φ (residue M.O a) = _
        rw [ResidueField.map_residue]
        rfl
      · show aeval (residue V' x) (Polynomial.map (residue M.O) Polynomial.X) =
          residue V' (ι (aeval (⟨c.2, hz⟩ : c.1) Polynomial.X))
        rw [Polynomial.map_X, aeval_X, aeval_X]
        rfl
    have h2 : residue V' (ι (aeval (⟨c.2, hz⟩ : c.1) h)) = 0 :=
      (RingHom.congr_fun e h).symm.trans hq
    rw [residue_eq_zero_iff, V'.valuation_lt_one_iff] at h2
    have h3 := rangeNonneg c.1 p hp _ het h ((hval' (aeval (⟨c.2, hz⟩ : c.1) h)).1 h2)
    apply hq0Impl
    ext n
    rw [coeff_map, coeff_zero, residue_eq_zero_iff]
    exact h3 n
  let Γ' : ModelValuationSubringFieldAdjoinData M :=
    { V := V'
      L := ResidueField V'
      ρ := residue V'
      gEqInl := residue_surjective
      base := fun a => hB _ (c.1.algebraMap_mem a)
      const := fun a => (ResidueField.map_residue φ a).symm
      specIdentity := ⟨c, hc, fun y hy => hB y hy, x, rfl, htrans⟩ }
  exact ⟨Γ', hB, fun y hy => (hval' y).1 hy⟩

end atlasCover_2

theorem atlasCover_2 : ModelConditionCondition_80 := by
  intro b M Γ W hW
  obtain ⟨c, hc, hcWImpl⟩ := M.atlas.cover W hW.1
  let toRingHomCodRestrict_2 : c.1 →+* W := (c.1.val.toRingHom).codRestrict W (fun y => hcWImpl y.2)
  let m : Ideal c.1 := (IsLocalRing.maximalIdeal W).comap toRingHomCodRestrict_2
  have hm : ∀ y : c.1, y ∈ m ↔ W.valuation y.1 < 1 := fun y => W.valuation_lt_one_iff (toRingHomCodRestrict_2 y)
  have : m.IsPrime := Ideal.comap_isPrime _ _
  have hIm : Ideal.map (algebraMap M.O c.1) (IsLocalRing.maximalIdeal M.O) ≤ m := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact (hm (algebraMap M.O c.1 a)).2 (hW.2 a ha)
  obtain ⟨p, hp, hpmImpl⟩ := Ideal.exists_minimalPrimes_le hIm
  obtain ⟨Γ', hB', hval'⟩ := atlasCover_2.yMemP M c hc p hp
  have hV : Γ.V = Γ'.V := b.modelCondition_4 M Γ Γ'
  have hbasisInProof : ∀ y ∈ c.1, y ∈ Γ.V := fun y hy => by rw [hV]; exact hB' y hy
  have hVW : ∀ y : c.1, Γ.V.valuation y.1 < 1 → W.valuation y.1 < 1 := fun y hy =>
    (hm y).1 (hpmImpl (hval' y (by rw [← hV]; exact hy)))
  have hunit : ∀ y : c.1, ¬ W.valuation y.1 < 1 → Γ.V.valuation y.1 = 1 := fun y hy =>
    le_antisymm ((Γ.V.valuation_le_one_iff _).2 (hbasisInProof _ y.2))
      (not_lt.1 (fun h => hy (hVW y h)))
  let m' : Ideal c.1.toSubring := m.comap (atlasCover_2.statement_eq_proof_type c.1)
  have : m'.IsPrime := Ideal.comap_isPrime _ _
  let intermediateFieldFrame := LocalSubring.ofPrime c.1.toSubring m'
  have hByIdentity_495 : ∀ x : intermediateFieldFrame.toSubring, x.1 ∈ Γ.V := by
    intro x
    obtain ⟨⟨y, s⟩, hysImpl⟩ := IsLocalization.surj m'.primeCompl x
    have e : x.1 * (s : c.1.toSubring).1 = y.1 := congrArg Subtype.val hysImpl
    have hs : ¬ W.valuation (s : c.1.toSubring).1 < 1 := fun h => s.2 ((hm _).2 h)
    have hValuationEqOne_4 := hunit ⟨_, (s : c.1.toSubring).2⟩ hs
    have hy := (Γ.V.valuation_le_one_iff _).2 (hbasisInProof _ y.2)
    rw [← e, map_mul, hValuationEqOne_4, mul_one] at hy
    exact (Γ.V.valuation_le_one_iff _).1 hy
  let incl : intermediateFieldFrame.toSubring →+* Γ.V := (intermediateFieldFrame.toSubring.subtype).codRestrict Γ.V hByIdentity_495
  let ρ' : intermediateFieldFrame.toSubring →+* Γ.L := Γ.ρ.comp incl
  obtain ⟨Q, hleInProof, hSupportMatrixEqBy⟩ := (LocalSubring.range ρ').exists_le_valuationSubring
  have hmem : ∀ x, ρ' x ∈ (LocalSubring.range ρ').toSubring := fun x => by
    rw [LocalSubring.range_toSubring]; exact RingHom.mem_range_self ρ' x
  let j : intermediateFieldFrame.toSubring →+* (LocalSubring.range ρ').toSubring := ρ'.codRestrict _ hmem
  have hj : Function.Surjective j := by
    rintro ⟨u, hu⟩
    rw [LocalSubring.range_toSubring] at hu
    obtain ⟨x, rfl⟩ := hu
    exact ⟨x, rfl⟩
  have hIsLocalHomIdentity : IsLocalHom j := IsLocalHom.of_surjective j hj
  let hAckBound : c.1 → intermediateFieldFrame.toSubring := fun y => algebraMap c.1.toSubring intermediateFieldFrame.toSubring ⟨y.1, y.2⟩
  have hIsUnitEqMulComm : ∀ y : c.1, IsUnit (hAckBound y) ↔ ¬ W.valuation y.1 < 1 := fun y =>
    (IsLocalization.AtPrime.isUnit_to_map_iff intermediateFieldFrame.toSubring m' (⟨y.1, y.2⟩ : c.1.toSubring)).trans
      (Ideal.mem_primeCompl_iff.trans (not_congr (hm y)))
  have hQ1Impl : ∀ y : c.1, Γ.ρ ⟨y.1, hbasisInProof _ y.2⟩ ∈ Q := fun y => hleInProof (j (hAckBound y)).2
  have hMvPolynomialIdentity_37 : ∀ f : Γ.V, f.1 ∈ c.1 → Γ.ρ f ∈ Q := fun f hf => hQ1Impl ⟨f.1, hf⟩
  have hQ2Impl : ∀ y : c.1, Q.valuation (Γ.ρ ⟨y.1, hbasisInProof _ y.2⟩) = 1 ↔ ¬ W.valuation y.1 < 1 := by
    intro y
    rw [← Q.valuation_eq_one_iff ⟨_, hQ1Impl y⟩, ← hIsUnitEqMulComm y]
    constructor
    · intro hu
      exact hIsLocalHomIdentity.map_nonunit _ (hSupportMatrixEqBy.map_nonunit _ hu)
    · intro hu
      exact (hu.map j).map (Subring.inclusion hleInProof)
  obtain ⟨-, W'', -, hScInProof_3⟩ := b.dimensionInProof_18 M.K Γ.L Γ.V Γ.ρ Q Γ.gEqInl
  have hIsOpenEqErase : Over M.AlgebraicClosureMvPolynomialCarrier Q := by
    intro a
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
    rw [← Γ.const a]
    exact hMvPolynomialIdentity_37 _ (c.1.algebraMap_mem a)
  obtain ⟨A, hA⟩ := b.dimensionInProof_59 M Γ Q hIsOpenEqErase
  have hDominatesEqBy_2 : DominatesImpl W'' (A : Set M.K) := by
    refine ⟨fun x hx => (hScInProof_3 ⟨x, hA.le hx⟩).1.2 ?_, fun x hx h1 =>
      hA.unit ⟨x, hA.le hx⟩ hx ((hScInProof_3 _).2.1 h1)⟩
    rw [← SetLike.mem_coe, ← hA.image]
    exact ⟨_, hx, rfl⟩
  have hWIdentity_6 : (c.1 : Set M.K) ⊆ W'' := fun y hy => (hScInProof_3 ⟨y, hbasisInProof y hy⟩).1.2 (hMvPolynomialIdentity_37 _ hy)
  have hValuationIff : ∀ y ∈ c.1, W.valuation y < 1 ↔ W''.valuation y < 1 := by
    intro y hy
    have h1 := (hScInProof_3 ⟨y, hbasisInProof y hy⟩).2
    have h2 := hQ2Impl ⟨y, hy⟩
    have h3 : W''.valuation y ≤ 1 := (W''.valuation_le_one_iff _).2 (hWIdentity_6 hy)
    constructor
    · intro h
      rcases h3.lt_or_eq with h4 | h4
      · exact h4
      · exact absurd h (h2.1 (h1.1 h4))
    · intro h
      by_contra h5
      exact (ne_of_lt h) (h1.2 (h2.2 h5))
  exact ⟨Q, A, hA, atlasCover_2.uLeToSubring hA hDominatesEqBy_2 hc hcWImpl hWIdentity_6 hValuationIff⟩

end Arithmetic.SmoothCurve
