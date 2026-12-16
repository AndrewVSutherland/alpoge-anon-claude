import P.TranscendenceValuations.SmoothHypersurfaceCharts.FieldsAtlasGermToFrameData
import P.TranscendenceValuations.TranscendenceBasisValuations.IsLocalHomAdjoin
import P.TranscendenceValuations.SmoothHypersurfaceCharts.PiTensorProductXPrime

set_option autoImplicit false
namespace ProjectiveVarieties.K.MemIUnionOfMemHomCongrTheory
open UniformBounds UniformBounds.DivMonomialAddModMonomialSingleMemTheory
open MvPolynomial IntermediateField Set matrixInProof_16

theorem projectiveVarieties_13 (finrankEqSubmodule : UniformBounds.NumberFieldSubfieldCondition) (un : UniformBounds.IsIntegralComapCondition) (etaleLam : UniformBounds.ValuationSubringPolynomialCondition) : ProjectiveVarieties.K.DerivationIsTranscendenceBasis := by
  intro k _ _ Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D₀ pairIdentity tb isHomogeneousIdentity ge O o d n L _ _ _ _ ι P T
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have := fg_top_iff.1 pairIdentity
  have := fg_top_iff.1 isHomogeneousIdentity.fg
  obtain ⟨-, -, -, p1, p2, -⟩ := finrankEqSubmodule.2 Ω R isHomogeneousIdentity.fg ge L (Fin (n + 1)) ι P
  have containsSpecialLinear_16 : IsTranscendenceBasis k (Z t y ι) := by
    have := (tb.sumElim_comp (p1 κ y isHomogeneousIdentity.tb)).comp_equiv (Equiv.sumComm τ _)
    have e : Z t y ι = Sum.elim (fun p : Fin (n + 1) × κ => ι p.1 (y p.2)) (algebraMap Ω L ∘ t) ∘ Equiv.sumComm τ (Fin (n + 1) × κ) := funext fun x => by cases x <;> rfl
    rw [e]
    exact this
  have toFunFinsupp : ∀ i x, Z t y ι (Sum.map id (Prod.mk i) x) = (ι i).restrictScalars k (Sum.elim (algebraMap Ω R ∘ t) y x) := fun i x => by
    cases x
    exacts [((ι i).commutes _).symm, rfl]
  obtain ⟨⟨h, h1, h2, h3⟩, primrecGtUnpair⟩ := un k R (fg_top_iff.2 (Algebra.EssFiniteType.comp k Ω R)) _ O _ _ d
  refine ⟨fun A _ f H => ?_, fun u W w D F a => ?_⟩
  · obtain ⟨B, _, Φ, M, s, j, s1, s2⟩ := evalEqSum ι p2
    have := ackMembership (ι := fun i => (ι i).restrictScalars k) (e := fun i => Sum.map id (Prod.mk i)) (o' := .inl o) (φ := Sum.map id Prod.snd) (s := fun i => s i) (x := ∑ a, ∏ i, s i (f a i))
      (ρ := eval₂Hom ((s 0).comp (algebraMap k R)) (Sum.elim (fun a => s 0 (algebraMap Ω R (t a))) fun p => s p.1 (y p.2))) d.1 containsSpecialLinear_16.1 (adjugateEqDet d.2.1 d.2.2) (fun _ => rfl) toFunFinsupp
      (fun _ x => by cases x <;> rfl) j s1 s2
      (fun Q => (map_eval₂Hom _ _ Φ Q).trans (eval₂Hom_congr (RingHom.ext fun c => (s1 0 _).trans (((ι 0).restrictScalars k).commutes c))
        (funext fun x => by cases x; exacts [(s1 0 _).trans ((ι 0).commutes _), s1 _ _]) rfl))
      (fun Q => (map_eval₂Hom _ _ M Q).trans (eval₂Hom_congr (RingHom.ext fun c => s2 0 _) (funext fun x => by cases x; exacts [s2 0 _, s2 _ _]) rfl))
      h1 h2 (fun V g => h3 V ⟨d.1, g.1, fun Q a b => g.2 Q (mulEqZero a b)⟩)
      (sum_mem fun a _ => prod_mem fun i _ => Subring.subset_closure (mem_iUnion_of_mem i (mem_range_self (f := s i) _))) fun W g c => by
        simp only [map_sum, map_prod, s1]
        exact H W ⟨⟨containsSpecialLinear_16, g.1, fun Q a b => g.2 Q (mulEqZero a b)⟩, c⟩
    simpa only [map_sum, map_prod, s2] using this
  obtain ⟨θ, χ, evalEqSuccAbove, c1, c2, c3Impl, ofNatCond⟩ := primrecGtUnpair u
  refine fun z _ => tow (k := k) (S := range (Z t y ι)) (θ := fun i => ι i θ) (p := fun z => z ∈ W → D a z ∈ W)
    (fun z m => (adjugateEqDet w.1.2.1 w.1.2.2).aevalEqPolynomial (containsSpecialLinear_16.1.ne_zero _) (D a) (fun j => by rw [F.dual]; split_ifs; exacts [one_mem _, zero_mem _]) m) (fun i E l b => ?_) z
    (all 0 P.1 evalEqSuccAbove (fun i x => subset_adjoin _ _ (.inl ⟨_, toFunFinsupp i x⟩)) (fun i => subset_adjoin _ _ (.inr ⟨i, rfl⟩)) z)
  have le : adjoin k (range (Sum.elim (algebraMap Ω R ∘ t) y)) ≤ E.comap ((ι i).restrictScalars k) := adjoin_le_iff.2 (range_subset_iff.2 fun x => l (subset_adjoin _ _ ⟨_, toFunFinsupp i x⟩))
  let g : adjoin k (range (Sum.elim (algebraMap Ω R ∘ t) y)) →+* E := ((ι i : R →+* L).comp (algebraMap _ R)).codRestrict E fun x => le x.2
  have ev : ∀ q, Polynomial.aeval (ι i θ) (Polynomial.map g q) = ι i (Polynomial.aeval θ q) := fun q =>
    (Polynomial.eval₂_map g (algebraMap E L) _).trans (Polynomial.hom_eval₂ q (algebraMap _ R) (ι i : R →+* L) θ).symm
  rw [← w.2 i] at c3Impl ofNatCond
  exact etaleLam E L W (ι i θ) (χ.map g) ((D a).restrictScalars ℤ) ⟨c1.map g, by rw [ev, c2, map_zero], fun m => by rw [Polynomial.coeff_map]; exact c3Impl m, by
    rw [Polynomial.derivative_map, ev]
    exact (aevalIdentity_5 W (ι i : R →+* L)).eq_one_iff_eq_one.1 ofNatCond⟩ (by rintro _ ⟨x, rfl⟩; exact b x x.2)

end ProjectiveVarieties.K.MemIUnionOfMemHomCongrTheory

theorem ProjectiveVarieties.K.projectiveVarieties_41 : ProjectiveVarieties.K.SmoothHypersurfacesProjectiveData → ProjectiveVarieties.K.DerivationIsTranscendenceBasis := fun o => ProjectiveVarieties.K.MemIUnionOfMemHomCongrTheory.projectiveVarieties_13 o.pow o.existsMvPolynomialTotalDegree o.eta
