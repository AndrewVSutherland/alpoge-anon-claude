import P.ArithmeticMiyaokaYau.NodalCharts.ReverseCondition

noncomputable section

namespace Arithmetic.Parshin.ToLinearMapSmulEqZModAddRightData

open SmoothCurve AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

theorem reverseIdentity {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) (p : R[X]) : (p.map f).reverse = p.reverse.map f := by
  unfold Polynomial.reverse
  rw [natDegree_map_eq_of_injective hf, reflect_map]

theorem formallyUnramifiedIdeal_2 {O : Type} [CommRing O] (b : O[X])
    (h : IsCoprime b (derivative b)) :
    Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {b, derivative b}) := by
  have htop : Ideal.span {b, derivative b} = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    obtain ⟨u, v, huv⟩ := h
    rw [← huv]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have : Subsingleton (O[X] ⧸ Ideal.span {b, derivative b}) :=
    Ideal.Quotient.subsingleton_iff.mpr htop
  exact ⟨Module.subsingleton (O[X] ⧸ Ideal.span {b, derivative b}) _⟩

theorem genusBound_2 (hb : IndependentGeneratorDimensionData) (C : SmoothCurve ℚ) (K : Type) [Field K] [Algebra ℚ K]
    (e : C.field ≃ₐ[ℚ] K) (hK : IsFunctionFieldImpl ℚ K) (ω : Fin 3 → Ω[K⁄ℚ])
    (hli : LinearIndependent ℚ ω) (hω : ∀ i, ω i ∈ submoduleInProof_56 ℚ K) : 3 ≤ C.genus := by
  have hfg := hb.dimensionInProof_7
  have : FiniteDimensional ℚ (submoduleInProof_56 ℚ K) := ((hfg ℚ K).2 hK).1
  have h3 : 3 ≤ Module.finrank ℚ (submoduleInProof_56 ℚ K) := by
    have hl : LinearIndependent ℚ (fun i => (⟨ω i, hω i⟩ : submoduleInProof_56 ℚ K)) :=
      LinearIndependent.of_comp (submoduleInProof_56 ℚ K).subtype hli
    simpa using hl.fintype_card_le_finrank
  have hK' := ((hfg ℚ K).1 (Module.finrank ℚ (submoduleInProof_56 ℚ K))).2 ⟨hK, rfl⟩
  have hC := (hb.matrixCondition_41 ℚ C.field K e _).1 hK'
  have hExpSymNonneg := ((hfg ℚ C.field).1 _).1 hC
  have hw := (hb.words' ℚ C).2.1
  unfold SmoothCurve.genus
  rw [hw, hExpSymNonneg.2]
  exact h3

theorem hchartHfield : ReverseCondition_2 := by
  intro hb hchart hfieldImpl hchartHfield_2 hContinuousEqBy_5
  obtain ⟨O, isDiscreteValuationRingComap_4, a, hO, h2, hmonImpl, hdegImpl, hSqLeM, hsq, hsqrImpl, hunr, hcop, oneLeExpExp, hc0, hc1⟩ := hchartHfield_2
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ :=
    hfieldImpl (a.map O.subtype) hSqLeM (by rw [hmonImpl.natDegree_map, hdegImpl])
  have hn1 : FinAdjoinIntegralClosureReverseData O x a := hchart ℚ K O x y a h2 hd hsq
    ⟨a.natDegree, by rw [hmonImpl.coeff_natDegree]; exact isUnit_one⟩ hunr
  have hn2 : FinAdjoinIntegralClosureReverseData O x⁻¹ a.reverse := hchart ℚ K O x⁻¹ (y / x ^ 4) a.reverse h2
    (by rw [← reverseIdentity hinj]; exact hdr) hsqrImpl
    ⟨0, by rw [coeff_zero_reverse, hmonImpl.leadingCoeff]; exact isUnit_one⟩
    (formallyUnramifiedIdeal_2 _ hcop)
  obtain ⟨C, 𝒳, hSubmoduleSubmoduleIdentity, t, i, ⟨e⟩, hiff⟩ := hContinuousEqBy_5 ℚ K O x a a.reverse hK hd.1 hn1 hn2 hcop
  refine ⟨C, O, 𝒳, hSubmoduleSubmoduleIdentity, t, i, hO, genusBound_2 hb C K e hK _ hli hreg, ?_, ?_⟩
  · rw [hiff]
    intro k _ _
    rw [Nat.cast_one, Set.encard_le_one_iff]
    rintro c d ⟨hOneLeC_3, hC2NeNonZeroDivisors⟩ ⟨hFinrankEqFinrankPos, hAevalNeRightNeZeroOfMul⟩
    rw [oneLeExpExp k c hOneLeC_3 hC2NeNonZeroDivisors, oneLeExpExp k d hFinrankEqFinrankPos hAevalNeRightNeZeroOfMul]
  · rw [hiff]
    intro h
    have h0 : (0 : IsLocalRing.ResidueField O) ∈
        {c : IsLocalRing.ResidueField O | aeval c a = 0 ∧ aeval c (derivative a) = 0} := by
      constructor
      · rw [← coeff_zero_eq_aeval_zero', IsLocalRing.ResidueField.algebraMap_eq,
          IsLocalRing.residue_eq_zero_iff]
        exact hc0
      · rw [← coeff_zero_eq_aeval_zero', IsLocalRing.ResidueField.algebraMap_eq,
          IsLocalRing.residue_eq_zero_iff, coeff_derivative]
        exact Ideal.mul_mem_right _ _ (by simpa using hc1)
    have hle := h (IsLocalRing.ResidueField O)
    have hempty := Set.encard_eq_zero.1 (nonpos_iff_eq_zero.1 (by simpa using hle))
    rw [hempty] at h0
    exact h0

end Arithmetic.Parshin.ToLinearMapSmulEqZModAddRightData
