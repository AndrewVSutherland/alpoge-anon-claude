import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace leadingCoeffEq

theorem orderIdentity_26 {F : Type} [Field F] {μ : Fˣ} {Φ : LaurentSeries F ≃ₐ[F] LaurentSeries F}
    (hΦ : GenusImpl.CoeffCondition_4 μ Φ) (y : LaurentSeries F) :
    (Φ y).order = y.order ∧ (Φ y).leadingCoeff = (μ : F) ^ y.order * y.leadingCoeff := by
  by_cases hy : y = 0
  · subst hy
    simp
  have h := hΦ y.order y (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
  have hc : y.coeff y.order ≠ 0 := by
    rw [← HahnSeries.leadingCoeff_eq]
    exact fun h0 => hy (HahnSeries.leadingCoeff_eq_zero.1 h0)
  have coeffInProof_58 : (Φ y).coeff y.order ≠ 0 := by
    rw [h.2]
    exact mul_ne_zero (Units.ne_zero _) hc
  have hNeInProof : Φ y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero coeffInProof_58
  have hordImpl : (Φ y).order = y.order := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero coeffInProof_58) ?_
    by_contra hlt
    have h0 := h.1 _ (not_le.1 hlt)
    rw [← HahnSeries.leadingCoeff_eq] at h0
    exact hNeInProof (HahnSeries.leadingCoeff_eq_zero.1 h0)
  refine ⟨hordImpl, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, hordImpl, h.2, HahnSeries.leadingCoeff_eq, Units.val_zpow_eq_zpow_val]

end leadingCoeffEq

theorem leadingCoeffEq : ArithmeticSmoothCurveCondition_41 := by
  intro hB hA hK hF F K _ _ _ _ g w O j hO hG ht T I hI hW
  obtain ⟨V, φ, hfoc, J, hJImpl, hfin, hunImpl⟩ := hW
  have edgeInProof_6 : EqvSetoidCondition g w.1 φ := hfoc.1
  obtain ⟨μ, Φ, hΦ, hLeadingCoeffEq_2, hex⟩ := hA F K g w O j hO hG ht V φ edgeInProof_6
  have hLeadingCoeffEq := (hF F K g w O j hO hG ht V φ hfoc).1
  have hsmImpl := (hK F K g w O j hO hG ht V φ edgeInProof_6 φ.1 (by simp)).1
  have hPL := (hB.haveIPrime F K g j hG ht).1
  have hoff : ∀ f, Arithmetic.MilnorWood.Field.ValuationSubringAlgebraMapCondition j f → j f ∈ regularOff j :=
    fun f hf => Algebra.subset_adjoin ⟨f, hf, rfl⟩
  let e0 : existsCharZeroIsAlgClosed_2 O φ.1 →ₐ[O] regularOff j :=
    { toFun := fun c => ⟨j c.1, hoff _ ((hLeadingCoeffEq c.1).1 c.2).1⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp
      commutes' := fun r => Subtype.ext (j.commutes (r : F)) }
  have he0 : ∀ c, ((e0 c : regularOff j) : LaurentSeries F) = j c.1 := fun c => rfl
  have hinj : Function.Injective e0 := fun a b h =>
    Subtype.ext ((j : K →+* LaurentSeries F).injective (show j a.1 = j b.1 by rw [← he0, ← he0, h]))
  let e := AlgEquiv.ofInjective e0 hinj
  have he : ∀ c, ((e c : regularOff j) : LaurentSeries F) = j c.1 := fun c => rfl
  let ι : regularOff j →ₐ[F] LaurentSeries F :=
    (Φ : LaurentSeries F →ₐ[F] LaurentSeries F).comp (regularOff j).val
  have hι : ∀ a, ι a = Φ a.1 := fun a => rfl
  have hBmem : ∀ a : regularOff j, a ∈ e0.range ↔ ∀ m, w.1 ((ι a).coeff m) ≤ 1 := by
    intro a
    obtain ⟨f, hf, hfaImpl⟩ := (hPL a.1).1 a.2
    rw [AlgHom.mem_range, hι, ← hfaImpl]
    constructor
    · rintro ⟨c, hc⟩
      have hcf : c.1 = f :=
        (j : K →+* LaurentSeries F).injective (show j c.1 = j f by rw [← he0, hc, hfaImpl])
      exact (hLeadingCoeffEq_2 f hf).1 (hcf ▸ ((hLeadingCoeffEq c.1).1 c.2).2)
    · intro hb
      exact ⟨⟨f, (hLeadingCoeffEq f).2 ⟨hf, (hLeadingCoeffEq_2 f hf).2 hb⟩⟩, Subtype.ext hfaImpl⟩

  have hIJ : I.comap e0.range.val = J.map (e : existsCharZeroIsAlgClosed_2 O φ.1 →+* e0.range) := by
    have key : ∀ c, e c ∈ I.comap e0.range.val ↔ c ∈ J := fun c => by
      rw [Ideal.mem_comap, hJImpl]
      exact hI c.1 _ (he c).symm
    refine le_antisymm (fun b hb => ?_) (Ideal.map_le_iff_le_comap.2 fun c hc => (key c).2 hc)
    have hb' : e (e.symm b) ∈ I.comap e0.range.val := by rwa [e.apply_symm_apply]
    have := Ideal.mem_map_of_mem (e : existsCharZeroIsAlgClosed_2 O φ.1 →+* e0.range) ((key _).1 hb')
    simpa using this
  let q := Ideal.quotientEquivAlg J (I.comap e0.range.val) e hIJ
  have hspanImpl : Submodule.span F (e0.range : Set (regularOff j)) = ⊤ := by
    refine eq_top_iff.2 fun a _ => ?_
    obtain ⟨f, hf, hfaImpl⟩ := (hPL a.1).1 a.2
    by_cases rEqZero : f = 0
    · have : a = 0 := Subtype.ext (by rw [← hfaImpl, rEqZero, map_zero]; rfl)
      rw [this]
      exact Submodule.zero_mem _
    obtain ⟨κ, L, _, _, _, ρ, hV, carrierInProof_18, hcon, hgen, hnr, hfr⟩ := edgeInProof_6
    let D : Arithmetic.MilnorWood.Field.NumberFieldFinrankCondition F K g :=
      { w := w, O := O.toSubring, V := V, κ := κ, L := L, ρ := ρ, φ := φ,
        mem := fun a => ⟨hO a, hV a⟩, gEqInl := carrierInProof_18, constants := hcon, genusImpl := ⟨hG, hgen⟩,
        regular := ⟨hnr, hfr⟩ }
    obtain ⟨c, hc⟩ := (hB.regular F K g D).2.2.1 f
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, Valuation.zero_iff] at hc
      exact rEqZero hc
    have hf' : Arithmetic.MilnorWood.Field.ValuationSubringAlgebraMapCondition j (algebraMap F K c⁻¹ * f) := fun P hP hy =>
      mul_mem (hP _) (hf P hP hy)
    have hV' : algebraMap F K c⁻¹ * f ∈ V := by
      rw [← ValuationSubring.valuation_le_one_iff, map_mul]
      rw [hc, ← map_mul, ← map_mul, inv_mul_cancel₀ hc0, map_one, map_one]
    have hx : e0 ⟨algebraMap F K c⁻¹ * f, (hLeadingCoeffEq _).2 ⟨hf', hV'⟩⟩ ∈ e0.range := ⟨_, rfl⟩
    have hax : a = c • e0 ⟨algebraMap F K c⁻¹ * f, (hLeadingCoeffEq _).2 ⟨hf', hV'⟩⟩ := by
      rw [Algebra.smul_def]
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, he0, map_mul, j.commutes, ← mul_assoc,
        ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul, hfaImpl]
    rw [hax]
    exact Submodule.smul_mem _ c (Submodule.subset_span hx)
  have := hsmImpl
  refine ⟨ι, μ, O.toSubring, e0.range, ⟨μ.ne_zero, fun f => ?_, fun k hk => ?_⟩, hO, hBmem, hspanImpl,
    Algebra.Smooth.of_equiv e, Module.Finite.equiv q.toLinearEquiv,
    Algebra.FormallyUnramified.of_equiv q⟩
  · rw [hι, (leadingCoeffEq.orderIdentity_26 hΦ f.1).1, (leadingCoeffEq.orderIdentity_26 hΦ f.1).2]
    simp
  · obtain ⟨f, hf, hordImpl, hlc, -⟩ := hex k hk.1
    exact ⟨Φ (j f.1), Submodule.subset_span ⟨⟨j f.1, hoff _ hf⟩, rfl⟩, hordImpl, hlc,
      (hLeadingCoeffEq_2 f.1 hf).1 f.2⟩

end Arithmetic.SmoothCurve
