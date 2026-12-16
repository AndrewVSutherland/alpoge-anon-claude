module
public import P.EllipticGaloisImages.ProductFormula.NumberFieldPrimeCondition
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.NumberFieldWeierstrassCurveCondition2
public import P.EllipticGaloisImages.QExpansionPrinciple.IdealHasSumCondition
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.FiniteDimensionalEqBaseChange
public import P.EllipticGaloisImages.ProductFormula.TMemRange
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.MulVecDet
public import P.EllipticGaloisImages.FrickeFunctions.FieldRangeMembership
public import P.EllipticGaloisImages.ProductFormula.VAddBound
public import P.EllipticGaloisImages.FrickeFunctions.DetIdentity

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem weierstrassCurveForallFinTwo (hU : WeierstrassCurvePeriodPairCondition) (pointInProof_17 : WeierstrassCurvePeriodPairCondition_2) (hTB : FInProof_2)
    (hF : PeriodPairLatticeCondition) (conjInProof_3 : NumberFieldWeierstrassCurveCondition_31) (formalMultilinearSeries_3 : CorollariesCondition_7)
    (withTopInProof_4 : SubringMulActionCondition) (fieldRangeInProof_4 : PrimeZModCondition_2) (cardCondition_61 : PrimeZModCondition) (iSupConstZero : PrimeZModCondition_3)
    (hJImpl : CorollariesCondition) (fieldRangeInProof_3 : PeriodPairCondition) (factorialInProof_9 : IdealHasSumCondition) : NumberFieldMatrixInfinitePlaceData := by
  intro K _ _ W₁ W₂ σ₀ p _ hΔ₁ hValueNeZero_20 hp
  obtain ⟨W, rfl, rfl⟩ : ∃ W : Fin 2 → WeierstrassCurve K, W 0 = W₁ ∧ W 1 = W₂ :=
    ⟨![W₁, W₂], rfl, rfl⟩
  have hW : ∀ i, (W i).Δ ≠ 0 := Fin.forall_fin_two.2 ⟨hΔ₁, hValueNeZero_20⟩
  have hp3 : 3 ≤ p := by omega
  obtain ⟨L, _, _, _, _, _, ι, rfl, ⟨ζ, hζ⟩, hcoord⟩ :=
    finiteDimensionalEqBaseChange hU pointInProof_17 hTB K W hW σ₀ p hp3
  have hV : ∀ i, ((W i).map (ι.comp (algebraMap K L))).Δ ≠ 0 := fun i => by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 (hW i)
  choose hPowIdentity_105 polynomialEqMvPolynomial hc using fun (V : WeierstrassCurve ℂ) (hV : V.Δ ≠ 0) =>
    xRepEqWeierstrassP hU pointInProof_17 V hV p
  choose e he using fun i : Fin 2 => tMemRange (W i) ι p (polynomialEqMvPolynomial _ (hV i))
    (hc _ (hV i)).2.2.1 (hc _ (hV i)).2.2.2.1 (hcoord i)
  let τ : Fin 2 → ℍ := fun i => ⟨(hPowIdentity_105 _ (hV i)).ω₁ / (hPowIdentity_105 _ (hV i)).ω₂, (hc _ (hV i)).2.1⟩
  have rpowLeRpowOfExponentLe : IsPrimitiveRoot ζ p := by
    have h1 : IsPrimitiveRoot (zModStdAddChar p) p := by
      have h := ZMod.stdAddChar_coe (N := p) 1
      simp only [Int.cast_one, mul_one] at h
      rw [zModStdAddChar, h]
      exact Complex.isPrimitiveRoot_exp p (NeZero.ne p)
    rw [← hζ] at h1
    exact h1.of_map_of_injective ι.injective
  have hcyc : ∀ x ∈ subringInProof_6 p, x ∈ ι.fieldRange := by
    intro x hx
    have hle : subringInProof_6 p ≤ ι.fieldRange.toSubring :=
      Subring.closure_le.2 (Set.singleton_subset_iff.2 ⟨ζ, hζ⟩)
    exact hle hx
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, ζ, W,
    e, τ, rfl, rfl, rpowLeRpowOfExponentLe, rfl, ?_, fun i => ⟨(he i).2.1, (he i).2.2⟩, ?_, ?_, ?_⟩
  · intro h01Impl
    have key : ∀ (V V' : WeierstrassCurve ℂ) (hV : V.Δ ≠ 0) (hV' : V'.Δ ≠ 0), V = V' →
        hPowIdentity_105 V hV = hPowIdentity_105 V' hV' ∧ ∀ v, (polynomialEqMvPolynomial V hV v).xRep 0 = (polynomialEqMvPolynomial V' hV' v).xRep 0 := by
      rintro V _ hV hV' rfl
      exact ⟨rfl, fun _ => rfl⟩
    have hk := key _ _ (hV 0) (hV 1) (by rw [h01Impl])
    refine ⟨UpperHalfPlane.ext ?_, fun v => ι.injective ?_⟩
    · change (hPowIdentity_105 _ (hV 0)).ω₁ / (hPowIdentity_105 _ (hV 0)).ω₂ = (hPowIdentity_105 _ (hV 1)).ω₁ / (hPowIdentity_105 _ (hV 1)).ω₂
      rw [hk.1]
    · rw [(he 0).1, (he 1).1]
      exact hk.2 v
  · intro i
    refine ⟨hPowIdentity_105 _ (hV i), (hc _ (hV i)).1, rfl, fun v hvImpl => ?_⟩
    rw [(he i).1 v, (hc _ (hV i)).2.2.2.2 v hvImpl, WeierstrassCurve.map_b₂]
    rfl
  · intro σ i M hM
    exact mulVecDet conjInProof_3 hTB (W i) (hW i) p hp3 (e i) ⟨(he i).2.1, (he i).2.2⟩ ζ
      rpowLeRpowOfExponentLe σ M hM
  · intro t N A r b β n m R hL ψ hψ
    have hj : ∀ i, modularFormDiscriminant (τ i) = ι (algebraMap K L (jInv (W i))) := by
      intro i
      obtain ⟨h2, h3⟩ := (hc _ (hV i)).1
      have hd : (W i).Δ = ((W i).c₄ ^ 3 - (W i).c₆ ^ 2) / 1728 := by
        rw [eq_div_iff (by norm_num), mul_comm]
        exact (W i).c_relation
      rw [powIdentity_67 fieldRangeInProof_3 (hPowIdentity_105 _ (hV i)) (τ i) rfl, h2, h3, WeierstrassCurve.map_c₄,
        WeierstrassCurve.map_c₆, jInv, hd]
      simp only [RingHom.comp_apply, map_div₀, map_sub, map_pow, map_ofNat]
      ring
    have hw : ∀ i k (v : Fin 2 → ZMod p), v ≠ 0 → periodPair_2 k p v (τ i) ∈ ι.fieldRange := by
      intro i k v hvImpl
      obtain ⟨h0, h1, h2⟩ := periodPairEqWeierstrassP p (hPowIdentity_105 _ (hV i)) (τ i) rfl v
      obtain ⟨hg2, hg3⟩ := (hc _ (hV i)).1
      obtain ⟨a, ha⟩ : ∃ a : L, 12 * (hPowIdentity_105 _ (hV i)).g₂ = ι a :=
        ⟨algebraMap K L (W i).c₄, by rw [hg2, WeierstrassCurve.map_c₄, RingHom.comp_apply]; ring⟩
      obtain ⟨c, hc'⟩ : ∃ c : L, 216 * (hPowIdentity_105 _ (hV i)).g₃ = ι c :=
        ⟨algebraMap K L (W i).c₆, by rw [hg3, WeierstrassCurve.map_c₆, RingHom.comp_apply]; ring⟩
      obtain ⟨x, hx⟩ : ∃ x : L,
          (hPowIdentity_105 _ (hV i)).weierstrassP (corollariesInProof_59 p (hPowIdentity_105 _ (hV i)) v) = ι x := by
        refine ⟨(e i v).xRep 0 + algebraMap K L (W i).b₂ / 12, ?_⟩
        rw [map_add, map_div₀, map_ofNat, (he i).1 v, (hc _ (hV i)).2.2.2.2 v hvImpl,
          WeierstrassCurve.map_b₂, RingHom.comp_apply]
        ring
      fin_cases k
      · change periodPair_2 0 p v (τ i) ∈ _
        rw [h0, ha, hc', hx]
        exact ⟨a * c * x / ((a ^ 3 - c ^ 2) / 1728), by simp [map_ofNat ι 1728]⟩
      · change periodPair_2 1 p v (τ i) ∈ _
        rw [h1, ha, hc', hx]
        exact ⟨a ^ 2 * x ^ 2 / ((a ^ 3 - c ^ 2) / 1728), by simp [map_ofNat ι 1728]⟩
      · change periodPair_2 2 p v (τ i) ∈ _
        rw [h2, ha, hc', hx]
        exact ⟨c * x ^ 3 / ((a ^ 3 - c ^ 2) / 1728), by simp [map_ofNat ι 1728]⟩
    have hb : ∀ i (k : Fin r), b k (τ i) ∈ ι.fieldRange := fun i k =>
      RedAlgebraMapMapAlgebraMapOnFunData.fieldRangeMembership withTopInProof_4 formalMultilinearSeries_3 fieldRangeInProof_4 cardCondition_61 iSupConstZero hJImpl fieldRangeInProof_3 hF ι hp hcyc (τ i)
        ⟨_, (hj i).symm⟩ (hw i) hL k
    have hR : R ψ (τ 0) (τ 1) ∈ ι.fieldRange := by
      have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hL.pos.2.ne'
      rw [eq_div_of_mul_eq hn ((mul_comm _ _).trans (hL.tensor ψ (τ 0) (τ 1) hψ))]
      refine Subfield.div_mem _ (Subfield.sum_mem _ fun k _ => Subfield.sum_mem _ fun k' _ =>
        Subfield.mul_mem _ (Subfield.mul_mem _ (hcyc _ (m ψ k k').2) (hb 0 k)) (hb 1 k')) ?_
      exact ⟨n, map_natCast ι n⟩
    obtain ⟨ρ, hρ⟩ := hR
    let θ : subringInProof_6 p →+* L := (ι.rangeRestrictFieldEquiv.symm : ι.fieldRange →+* L).comp
      ((subringInProof_6 p).subtype.codRestrict ι.fieldRange fun x => hcyc x x.2)
    have hθ : ∀ x, ι (θ x) = x := fun x => ι.rangeRestrictFieldEquiv_apply_symm_apply _
    refine ⟨ρ, hρ, fun w => ?_, fun σ => ?_⟩
    · exact RedAlgebraMapMapAlgebraMapOnFunData.vAddBound_3 factorialInProof_9 ι θ hθ hL (τ 0) (τ 1) _ _ (hj 0).symm (hj 1).symm
        ψ hψ ρ hρ w
    · exact RedAlgebraMapMapAlgebraMapOnFunData.detIdentity_24 withTopInProof_4 formalMultilinearSeries_3 hJImpl ι hcyc hL (τ 0) (τ 1) (fun k => ⟨hb 0 k, hb 1 k⟩)
        _ _ (hj 0).symm (hj 1).symm ψ hψ ρ hρ σ

end Corollaries
