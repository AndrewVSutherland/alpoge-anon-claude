import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

theorem isNoetherianRingChart_2 {L K : Type} [Field L] [Field K] [Algebra L K] (X : Model L K)
    (b : Fin (X.M + 1)) : IsNoetherianRing (X.chartImpl b) := by
  classical
  apply isNoetherianRing_of_fg
  have h : Set.range (fun i => X.x i / X.x b) =
      ((Finset.univ.image fun i => X.x i / X.x b : Finset K) : Set K) := by
    simp
  unfold Model.chartImpl
  rw [h]
  exact Subalgebra.fg_adjoin_finset _

theorem isNoetherianRingInProof_4 {L K : Type} [Field L] [Field K] [Algebra L K] (X : Model L K)
    (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.chartImpl b)) (O : ValuationSubring K)
    (hO : (O : Set K) = X.localRingImpl b q) : IsNoetherianRing O := by
  have := isNoetherianRingChart_2 X b
  have hmem : ∀ y ∈ X.localRingImpl b q, y ∈ O := fun y hy => by
    rw [← hO] at hy; exact hy
  have hchart : ∀ a ∈ X.chartImpl b, a ∈ O := fun a ha => hmem a (aMemLocalRing q ha)
  let f : X.chartImpl b →+* O :=
    { toFun := fun a => ⟨a, hchart a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine isNoetherianRing_iff.2 ⟨fun I => ?_⟩
  have hI : I = Ideal.map f (Ideal.comap f I) := by
    refine le_antisymm (fun a ha => ?_) Ideal.map_comap_le
    have ha2Impl : (a : K) ∈ X.localRingImpl b q := by rw [← hO]; exact a.2
    obtain ⟨s, hs, hsa⟩ := ha2Impl
    let c : X.chartImpl b := ⟨(s : K) * a, hsa⟩
    have hfc : f c = f s * a := rfl
    have hc : c ∈ Ideal.comap f I := by
      rw [Ideal.mem_comap, hfc]; exact Ideal.mul_mem_left I _ ha
    have hinv : (s : K)⁻¹ ∈ O := hmem _ (localRingMembership hs)
    have hs0 : (s : K) ≠ 0 := dNeZero hs
    have ha' : a = (⟨(s : K)⁻¹, hinv⟩ : O) * f c := by
      apply Subtype.ext
      change (a : K) = (s : K)⁻¹ * ((s : K) * a)
      rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
    rw [ha']
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem f hc)
  rw [hI]
  exact Ideal.FG.map (IsNoetherian.noetherian (Ideal.comap f I)) f

theorem localRingChart : UnitIsUnitPosEuclideanDomainData := by
  intro L K _ _ _ X O ⟨hNeInProof, b, q, hO⟩
  have hmem : ∀ y ∈ X.localRingImpl b q, y ∈ O := fun y hy => by
    rw [← hO] at hy; exact hy
  refine ⟨fun a => hmem _ (aMemLocalRing q ((X.chartImpl b).algebraMap_mem a)), ?_⟩
  have := isNoetherianRingInProof_4 X b q O hO
  have hfieldImpl : IsLocalRing.maximalIdeal O ≠ ⊥ := by
    intro h
    apply hNeInProof
    rw [eq_top_iff]
    intro x _
    by_contra hx
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
    have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    have hnuImpl : (⟨x⁻¹, hinv⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      apply hx
      have : x = (w : K) := by
        have hw' : x⁻¹ * (w : K) = 1 := congrArg Subtype.val hw
        field_simp at hw'
        exact hw'.symm
      rw [this]; exact w.2
    rw [h, Ideal.mem_bot] at hnuImpl
    exact inv_ne_zero hx0 (congrArg Subtype.val hnuImpl)
  have : IsDiscreteValuationRing O :=
    { (inferInstance : IsPrincipalIdealRing O), (inferInstance : IsLocalRing O) with
      not_a_field' := hfieldImpl }
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hspanImpl := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hValueNeZero_16 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have hValuationEqBy_11 : O.valuation (ϖ : K) < 1 := by
    rw [← ValuationSubring.valuation_lt_one_iff, hspanImpl]
    exact Ideal.mem_span_singleton_self ϖ
  refine ⟨ϖ, ⟨hValueNeZero_16, fun a => ⟨fun ha => ?_, fun ha => lt_of_le_of_lt ha hValuationEqBy_11⟩⟩,
    fun a ha0 => ?_⟩
  · have haO : a ∈ O := (O.valuation_le_one_iff a).1 ha.le
    have hm : (⟨a, haO⟩ : O) ∈ IsLocalRing.maximalIdeal O :=
      (ValuationSubring.valuation_lt_one_iff O ⟨a, haO⟩).2 ha
    rw [hspanImpl, Ideal.mem_span_singleton'] at hm
    obtain ⟨c, hc⟩ := hm
    have hc' : a = (c : K) * ϖ := (congrArg Subtype.val hc).symm
    rw [hc', map_mul]
    exact mul_le_of_le_one_left' (O.valuation_le_one c)
  · rcases O.mem_or_inv_mem a with haO | haO
    · have hne0 : (⟨a, haO⟩ : O) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne0 hϖ
      refine ⟨n, ?_⟩
      have hu' : a = ((u : O) : K) * (ϖ : K) ^ n := by
        have := congrArg Subtype.val hu
        simpa using this
      rw [hu', map_mul, map_pow, O.valuation_unit u, one_mul, zpow_natCast]
    · have hne0 : (⟨a⁻¹, haO⟩ : O) ≠ 0 := fun h =>
        inv_ne_zero ha0 (congrArg Subtype.val h)
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne0 hϖ
      refine ⟨-(n : ℤ), ?_⟩
      have hu' : a⁻¹ = ((u : O) : K) * (ϖ : K) ^ n := by
        have := congrArg Subtype.val hu
        simpa using this
      have hvImpl : O.valuation a⁻¹ = O.valuation (ϖ : K) ^ n := by
        rw [hu', map_mul, map_pow, O.valuation_unit u, one_mul]
      rw [map_inv₀] at hvImpl
      rw [zpow_neg, zpow_natCast, ← hvImpl, inv_inv]

end Arithmetic.GeneralTypeModels
