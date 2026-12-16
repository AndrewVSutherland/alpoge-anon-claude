import P.EffectiveAbelianVarieties.UniformTorsionBounds.ToGrpOfAdd2

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.CardNsmulEqZeroLeIsAddCyclicTheory
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative
open SiegelModularVarieties (idealMvPowerSeries_2)
open SiegelModularVarieties.MumfordTateBounds (snocLast)

theorem mulIdentity_25 {I : Type} [Fintype I] [DecidableEq I] (n : ℕ+) (a b : Matrix I I subringZMod) :
    fractionRingAlgebraMap n (a * b) = fractionRingAlgebraMap n a * fractionRingAlgebraMap n b :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp subringZMod.subtype)

variable {K : Ground}

theorem comapIffValuation_2 (e : Algebraic →+* ℂ) {k : snocLast} (r : subgroupRingAut k →* DualCondition K) (c : subgroupRingAut k →* subgroupRingAut k) (hr : MeasureSubgroupEquivCondition e r)
    (hc : StarRingEndContainsSpecialLinear c) (s : subgroupRingAut k) (x : Algebraic) (hx : IsCM x) : r (c s) x = r s x := by
  obtain ⟨y, hy⟩ := hx
  have h : e (r s y) = starRingEnd ℂ (e (r s x)) := hy (e.comp (r s : Algebraic →+* Algebraic))
  apply e.injective
  calc e (r (c s) x) = (c s).1 (e x) := hr _ _
    _ = starRingEnd ℂ (s.1 (starRingEnd ℂ (e x))) := hc _ _
    _ = starRingEnd ℂ (e (r s y)) := by rw [← hy e, hr]
    _ = e (r s x) := by rw [h, Complex.conj_conj]

theorem inlIdentity {A : AbelianVariety K} {g : ℕ} (Φ : frameInProof A g) (e : Algebraic →+* ℂ) {k : snocLast} (r : subgroupRingAut k →* DualCondition K)
    (c : subgroupRingAut k →* subgroupRingAut k) (hr : MeasureSubgroupEquivCondition e r) (hc : StarRingEndContainsSpecialLinear c) (n : ℕ+) (p : idealMvPowerSeries_2 g → ZMod n)
    (hP : ∀ s : DualCondition K, (∀ x, IsCM x → s x = x) → arithmeticAction s (Φ.t n (ofAdd p)) = Φ.t n (ofAdd p)) (s : subgroupRingAut k) :
    fractionRingAlgebraMap n ((Φ.L.comapSubmodule r).ρ (c s)) *ᵥ p = fractionRingAlgebraMap n ((Φ.L.comapSubmodule r).ρ s) *ᵥ p := by
  have hu : ∀ x, IsCM x → ((r s)⁻¹ * r (c s)) x = x := fun x hx => by
    rw [AlgEquiv.mul_apply, comapIffValuation_2 e r c hr hc s x hx, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  have h1 : fractionRingAlgebraMap n (Φ.L.ρ ((r s)⁻¹ * r (c s))) *ᵥ p = p := by
    have h := hP _ hu
    rw [Φ.law] at h
    exact ofAdd.injective ((Φ.mulEqIsOfFinOrder n).1 h)
  show fractionRingAlgebraMap n (Φ.L.ρ (r (c s))) *ᵥ p = fractionRingAlgebraMap n (Φ.L.ρ (r s)) *ᵥ p
  conv_lhs => rw [← mul_inv_cancel_left (r s) (r (c s))]
  rw [map_mul, mulIdentity_25, ← Matrix.mulVec_mulVec, h1]

def degreeOfEqMinpoly (K : Ground) : Over.mk (specMap (algebraMap K Algebraic)) ⟶ Over.mk (specMap (RingHom.id K)) :=
  Over.homMk (specMap (algebraMap K Algebraic)) (by simp [specMap])

theorem injectiveGt_5 {A : AbelianVariety K} : Function.Injective fun P : A.Point (RingHom.id K) => degreeOfEqMinpoly K ≫ P := by
  intro P Q h
  haveI : Epi (specMap (algebraMap K Algebraic)) := Flat.epi_of_flat_of_surjective _
  have h' : specMap (algebraMap K Algebraic) ≫ P.left = specMap (algebraMap K Algebraic) ≫ Q.left :=
    congrArg CommaMorphism.left h
  exact Over.OverMorphism.ext ((cancel_epi _).1 h')

theorem arithmeticActionIdentity_140 {A : AbelianVariety K} (s : DualCondition K) (P : A.Point (RingHom.id K)) : arithmeticAction s (degreeOfEqMinpoly K ≫ P) = degreeOfEqMinpoly K ≫ P := by
  unfold arithmeticAction
  rw [← Category.assoc]
  congr 1
  ext
  simp only [Over.comp_left, Over.homMk_left, degreeOfEqMinpoly, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)

theorem isOfFinOrderInProof_6 {A : AbelianVariety K} (P : A.Point (RingHom.id K)) (h : IsOfFinOrder P) :
    IsOfFinOrder (degreeOfEqMinpoly K ≫ P) := by
  obtain ⟨n, hn, hSumMemRange⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← MonObj.comp_pow, hSumMemRange, MonObj.comp_one]⟩

end TorsionPoints.P.CardNsmulEqZeroLeIsAddCyclicTheory

open AbelianSetting CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative in
theorem TorsionPoints.P.torsionPoints_25 : TorsionPoints.ElimInrFrameCondition_5 := by
  unfold TorsionPoints.ElimInrFrameCondition_5 TorsionPoints.elimInr
  intro K _ A _ e g Φ k r c X Y hr hc hXY ht
  obtain ⟨m, hm⟩ : ∃ m : ℕ+, (m : ℕ) = X.factorial := ⟨⟨X.factorial, Nat.factorial_pos X⟩, rfl⟩
  obtain ⟨N, inlInr, hNX, hN⟩ := ht m
  have key : ∀ P : TorsionPoints.GeometricPoint A, (∀ s : TorsionPoints.DualCondition K, (∀ x, TorsionPoints.IsCM x → s x = x) → TorsionPoints.arithmeticAction s P = P) → ∀ n : ℕ+,
      P ^ (n : ℕ) = 1 → ∃ p, Φ.t n (ofAdd p) = P ∧
        ∀ s, TorsionPoints.fractionRingAlgebraMap n ((Φ.L.comapSubmodule r).ρ (c s)) *ᵥ p = TorsionPoints.fractionRingAlgebraMap n ((Φ.L.comapSubmodule r).ρ s) *ᵥ p := by
    intro P hfix n hn
    obtain ⟨p, hp⟩ := MonoidHom.mem_range.1 (((Φ.mulEqIsOfFinOrder n).2 P).2 hn)
    have hp' : Φ.t n (ofAdd (toAdd p)) = P := by simpa using hp
    exact ⟨toAdd p, hp', TorsionPoints.P.CardNsmulEqZeroLeIsAddCyclicTheory.inlIdentity Φ e r c hr hc n _ (fun s hs => by rw [hp']; exact hfix s hs)⟩
  have hS : {P : TorsionPoints.GeometricPoint A | IsOfFinOrder P ∧ ∀ s : TorsionPoints.DualCondition K, (∀ x, TorsionPoints.IsCM x → s x = x) → TorsionPoints.arithmeticAction s P = P} ⊆
      (fun p => Φ.t m (ofAdd p)) ''
        ↑(Fintype.piFinset fun _ : SiegelModularVarieties.idealMvPowerSeries_2 g => Finset.univ.filter fun x : ZMod m => N • x = 0) := by
    rintro P ⟨hf, hfix⟩
    obtain ⟨n0, hn0Impl⟩ : ∃ n0 : ℕ+, (n0 : ℕ) = orderOf P := ⟨⟨orderOf P, hf.orderOf_pos⟩, rfl⟩
    obtain ⟨p0, hp0, hv0Impl⟩ := key P hfix n0 (by rw [hn0Impl]; exact pow_orderOf_eq_one P)
    obtain ⟨inlInr_2, h00Impl, hMatrixEqMatrixCondition, h0⟩ := ht n0
    have hP0 : P ^ inlInr_2 = 1 := by rw [← hp0, ← map_pow, ← ofAdd_nsmul, h0 p0 hv0Impl, ofAdd_zero, map_one]
    obtain ⟨j, hj⟩ := Nat.dvd_factorial h00Impl hMatrixEqMatrixCondition
    obtain ⟨p, hp, hvImpl⟩ := key P hfix m (by rw [hm, hj, pow_mul, hP0, one_pow])
    refine ⟨p, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩), hp⟩
    have := congrFun (hN p hvImpl) i
    simpa using this
  have hc2Impl : ((Fintype.piFinset fun _ : SiegelModularVarieties.idealMvPowerSeries_2 g => Finset.univ.filter fun x : ZMod m => N • x = 0).card : ℕ∞) ≤ Y := by
    have : (Fintype.piFinset fun _ : SiegelModularVarieties.idealMvPowerSeries_2 g => Finset.univ.filter fun x : ZMod m => N • x = 0).card ≤
        N ^ Fintype.card (SiegelModularVarieties.idealMvPowerSeries_2 g) := by
      rw [Fintype.card_piFinset, ← Finset.card_univ]
      refine Finset.prod_le_pow_card _ _ _ fun _ _ => ?_
      convert IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod m) inlInr using 2
    exact_mod_cast this.trans ((Nat.pow_le_pow_left hNX _).trans hXY)
  have h1 : {P : TorsionPoints.GeometricPoint A | IsOfFinOrder P ∧ ∀ s : TorsionPoints.DualCondition K, (∀ x, TorsionPoints.IsCM x → s x = x) → TorsionPoints.arithmeticAction s P = P}.encard
      ≤ Y :=
    (Set.encard_le_encard hS).trans ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard]; exact hc2Impl))
  refine ⟨h1, le_trans ?_ h1⟩
  have hinj : Set.InjOn (fun P : A.Point (RingHom.id K) => TorsionPoints.P.CardNsmulEqZeroLeIsAddCyclicTheory.degreeOfEqMinpoly K ≫ P) {P | IsOfFinOrder P} :=
    fun _ _ _ _ h => TorsionPoints.P.CardNsmulEqZeroLeIsAddCyclicTheory.injectiveGt_5 h
  rw [← hinj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact ⟨TorsionPoints.P.CardNsmulEqZeroLeIsAddCyclicTheory.isOfFinOrderInProof_6 P hP, fun s _ => TorsionPoints.P.CardNsmulEqZeroLeIsAddCyclicTheory.arithmeticActionIdentity_140 s P⟩
