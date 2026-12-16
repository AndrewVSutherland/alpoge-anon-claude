import P.CurvesOverFunctionFields.FieldOfModuli.PowerSeries
import P.CurvesOverFunctionFields.FieldOfModuli.Derivation3
import P.CurvesOverFunctionFields.FieldOfModuli.Matrix
import P.CurvesOverFunctionFields.FieldOfModuli.RangeEqTop

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli

namespace PowerSeriesConstantCoeffTheory

open PowerSeries

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem powerSeriesMembership_13 (φ : F →+* PowerSeries F) (g : PowerSeries Ω) :
    PowerSeries.map (algebraMap Ω F) g ∈ rangeEqTop Ω φ :=
  Subring.subset_closure (Or.inl ⟨g, rfl⟩)

theorem subringSubsetClosureMem_7 (φ : F →+* PowerSeries F) (f : F) : φ f ∈ rangeEqTop Ω φ :=
  Subring.subset_closure (Or.inr ⟨f, rfl⟩)

end PowerSeriesConstantCoeffTheory

open PowerSeries PowerSeriesConstantCoeffTheory

theorem hflatCharZero : TopBotCondition_3 := by
  intro hL cardCondition_61 Ω F _ _ _ _ hPolynomialMembership hg d hlinImpl ⟨a, ha, hflatImpl⟩ μ hμ
  have : CharZero Ω := hPolynomialMembership.charZeroInProof
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  obtain ⟨x, hxt, -⟩ := hPolynomialMembership.heightOneSpectrumEqAsIdeal
  have hnc : ∀ c : Ω, x ≠ algebraMap Ω F c := fun c h => hxt (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hL.frameCondition Ω F x hnc
  let X : Frame Ω F := ⟨x, D, hD⟩
  obtain ⟨IsHomogeneousCondition, detFinThree_13⟩ := cardCondition_61 Ω d
  obtain ⟨placeInProof_3, hEa⟩ := cardCondition_61 F a
  let A0Impl : F →+ F := AddMonoidHom.mk' (fun f => a f) (map_add a)
  let T : F →+ F := AddMonoidHom.mk' (fun q => a q + 3 * q * X.D (a X.x)) fun f g => by
    simp only [map_add]; ring
  have hT : ∀ f g, T (f * g) = A0Impl f * g + f * T g := fun f g => by
    simp only [T, A0Impl, AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul]; ring
  have hPlaceEqPowerSeries : ∀ f, placeInProof_3 f = powerSeries_25 A0Impl f := fun f => by
    ext n; rw [hEa, coeffEqFactorial]; rfl
  have hiterImpl : ∀ (n : ℕ) (c : Ω), a^[n] (algebraMap Ω F c) = algebraMap Ω F (d^[n] c) := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih => intro c; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ha, ih]
  have hd : ∀ c, placeInProof_3 (algebraMap Ω F c) = PowerSeries.map (algebraMap Ω F) (IsHomogeneousCondition c) := fun c => by
    ext n; rw [hEa, coeff_map, detFinThree_13, hiterImpl, map_rat_smul]
  have hC : ∀ z : ℂ, IsHomogeneousCondition (algebraMap ℂ Ω z) = PowerSeries.C (algebraMap ℂ Ω z) := fun z => by
    ext n; rw [detFinThree_13, coeff_C]
    rcases n with _ | n
    · simp
    · rw [Function.iterate_succ_apply, hlinImpl, Function.iterate_fixed (map_zero d)]; simp
  let V := X.R 3 0
  have : FiniteDimensional Ω V := hL.ratFunc_5 Ω F _
  let ElimInrBindCondition : F → PowerSeries F := powerSeries_25 T
  have dvdRefl : ∀ (n : ℕ), ∀ q ∈ V, T^[n] q ∈ V := by
    intro n
    induction n with
    | zero => intro q hq; exact hq
    | succ n ih =>
      intro q hq
      rw [Function.iterate_succ_apply]
      exact ih _ (addMembership_11 hL X ha hflatImpl hq)
  have hCoeffIdentity_99 : ∀ q ∈ V, ∀ n, coeff n (ElimInrBindCondition q) ∈ V := fun q hq n => by
    rw [coeffEqFactorial, Rat.smul_def, ← map_ratCast (algebraMap Ω F), ← Algebra.smul_def]
    exact V.smul_mem _ (dvdRefl n q hq)
  have hPowerSeries_4 : ∀ q, q ≠ 0 → ElimInrBindCondition q ≠ 0 := fun q hq h => by
    have := constantCoeffEqF_2 T q
    rw [show powerSeries_25 T q = 0 from h, map_zero] at this
    exact hq this.symm
  have infinitePlaceInProof_41 : ∀ f q, ElimInrBindCondition (f * q) = placeInProof_3 f * ElimInrBindCondition q := fun f q => by
    rw [hPlaceEqPowerSeries]; exact powerSeriesIdentity_31 A0Impl T hT f q
  let b := Module.finBasis Ω V
  have hPowerSeriesIdentity_15 : ∀ q ∈ V, ElimInrBindCondition q ∈ rangeEqTop Ω (PowerSeries.C (R := F)) := fun q hq => by
    rw [← powerSeriesEqG b (ElimInrBindCondition q) (hCoeffIdentity_99 q hq)]
    exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (powerSeriesMembership_13 _ _) (subringSubsetClosureMem_7 _ _)
  have hgen := hL.ratFunc_37 Ω F X 3 (Or.inr ⟨rfl, hg⟩)
  have h1 : ∀ f, ∃ u ∈ rangeEqTop Ω (PowerSeries.C (R := F)), ∃ v ∈ rangeEqTop Ω (PowerSeries.C (R := F)),
      v ≠ 0 ∧ placeInProof_3 f * v = u := by
    let S := intermediateFieldInProof_42 Ω placeInProof_3 (rangeEqTop Ω (PowerSeries.C (R := F))) fun c => hd c ▸ powerSeriesMembership_13 _ _
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      rintro f ⟨q, hq, q', hq', hq0Impl, rfl⟩
      refine ⟨ElimInrBindCondition q, hPowerSeriesIdentity_15 q hq, ElimInrBindCondition q', hPowerSeriesIdentity_15 q' hq', hPowerSeries_4 q' hq0Impl, ?_⟩
      rw [← infinitePlaceInProof_41, div_mul_cancel₀ q hq0Impl]
    intro f
    exact (show f ∈ S from hS ▸ IntermediateField.mem_top)
  let M : Matrix _ _ (PowerSeries Ω) := fun k l => matrixInProof_74 b (ElimInrBindCondition (b k)) l
  have hM : ∀ k, ElimInrBindCondition (b k) = ∑ l, PowerSeries.map (algebraMap Ω F) (M k l) * C (b l : F) :=
    fun k => (powerSeriesEqG b _ (hCoeffIdentity_99 _ (b k).2)).symm
  have hM0Impl : M.map constantCoeff = 1 := by
    ext k l
    rw [Matrix.map_apply, constantCoeffEqRepr b _ (b k) (constantCoeffEqF_2 T _),
      Module.Basis.repr_self, Matrix.one_apply, Finsupp.single_apply]
  have hdetImpl : IsUnit M.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, hM0Impl,
      Matrix.det_one]
    exact isUnit_one
  have hNM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdetImpl
  have sizesInProof_6 : ∀ l, C (b l : F) =
      ∑ k, PowerSeries.map (algebraMap Ω F) (M⁻¹ l k) * ElimInrBindCondition (b k) := fun l => by
    simp_rw [hM, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, hNM, Matrix.one_apply]
    simp
  have hβ : ∀ q ∈ V, ∃ β : _ → PowerSeries Ω,
      C q = ∑ k, PowerSeries.map (algebraMap Ω F) (β k) * ElimInrBindCondition (b k) := fun q hq => by
    refine ⟨fun k => ∑ l, PowerSeries.C (b.repr ⟨q, hq⟩ l) * M⁻¹ l k, ?_⟩
    have hq' := congrArg Subtype.val (b.sum_repr ⟨q, hq⟩)
    rw [Submodule.coe_sum] at hq'
    change _ = q at hq'
    conv_lhs => rw [← hq']
    simp_rw [map_sum, Submodule.coe_smul, Algebra.smul_def, map_mul, ← map_C, sizesInProof_6,
      Finset.mul_sum, ← mul_assoc, ← map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h2 : ∀ f, ∃ u ∈ rangeEqTop Ω placeInProof_3, ∃ v ∈ rangeEqTop Ω placeInProof_3, v ≠ 0 ∧ PowerSeries.C f * v = u := by
    let S := intermediateFieldInProof_42 Ω (PowerSeries.C (R := F)) (rangeEqTop Ω placeInProof_3) fun c => by
      rw [← map_C]; exact powerSeriesMembership_13 _ _
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      rintro f ⟨q, hq, q', hq', hq0Impl, rfl⟩
      obtain ⟨β, aevalInProof_94⟩ := hβ q hq
      obtain ⟨β', hHq_7⟩ := hβ q' hq'
      have hb : ∀ k, ElimInrBindCondition (b k) = placeInProof_3 ((b k : F) / q') * ElimInrBindCondition q' := fun k => by
        rw [← infinitePlaceInProof_41, div_mul_cancel₀ _ hq0Impl]
      set u := ∑ k, PowerSeries.map (algebraMap Ω F) (β k) * placeInProof_3 ((b k : F) / q')
      set v := ∑ k, PowerSeries.map (algebraMap Ω F) (β' k) * placeInProof_3 ((b k : F) / q')
      have hu : C q = u * ElimInrBindCondition q' := by
        rw [aevalInProof_94, Finset.sum_mul]; simp_rw [hb, mul_assoc]
      have hvImpl : C q' = v * ElimInrBindCondition q' := by
        rw [hHq_7, Finset.sum_mul]; simp_rw [hb, mul_assoc]
      have hmem : ∀ β : _ → PowerSeries Ω,
          ∑ k, PowerSeries.map (algebraMap Ω F) (β k) * placeInProof_3 ((b k : F) / q') ∈ rangeEqTop Ω placeInProof_3 :=
        fun β => Subring.sum_mem _ fun k _ =>
          Subring.mul_mem _ (powerSeriesMembership_13 _ _) (subringSubsetClosureMem_7 _ _)
      refine ⟨u, hmem β, v, hmem β', ?_, ?_⟩
      · intro h0
        have h := congrArg constantCoeff hvImpl
        rw [h0, zero_mul, constantCoeff_C, map_zero] at h
        exact hq0Impl h
      · refine mul_right_cancel₀ (hPowerSeries_4 q' hq0Impl) ?_
        rw [← hu, mul_assoc, ← hvImpl, ← map_mul, div_mul_cancel₀ q hq0Impl]
    intro f
    exact (show f ∈ S from hS ▸ IntermediateField.mem_top)
  have key := powerSeriesPlace IsHomogeneousCondition placeInProof_3 hd hC x hxt h1 h2 μ hμ
  have h := congrArg (coeff 1) key
  rw [detFinThree_13, coeff_C] at h
  simpa using h

end Arithmetic.FunctionFieldCurves.FieldOfModuli
