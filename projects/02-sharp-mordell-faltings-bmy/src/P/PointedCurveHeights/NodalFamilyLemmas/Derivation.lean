import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



open CategoryTheory AlgebraicGeometry NodalFamily

def dualNumber_31 {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B]
    [Algebra A k] [Algebra B k] [IsScalarTower A B k] (d : Derivation A B k) :
    B →+* DualNumber k where
  toFun b := TrivSqZeroExt.inl (algebraMap B k b) + TrivSqZeroExt.inr (d b)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' x y := by
    refine TrivSqZeroExt.ext (by simp) ?_
    rw [DualNumber.snd_mul]
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, add_zero, zero_add]
    rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def]
    ring
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' x y := TrivSqZeroExt.ext (by simp) (by simp)

def derivationInProof_114 {E R k : Type} [Field E] [CommRing R] [Field k] [Algebra E R]
    [Algebra R k] [Algebra E k] [IsScalarTower E R k] (μ : R →ₐ[E] DualNumber k)
    (h : ∀ r, (μ r).fst = algebraMap R k r) : Derivation E R k where
  toFun r := (μ r).snd
  map_add' x y := by simp
  map_smul' c x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change (μ (x * y)).snd = x • (μ y).snd + y • (μ x).snd
    rw [map_mul, DualNumber.snd_mul, h, h, Algebra.smul_def, Algebra.smul_def]
    ring

theorem existsEtaleChartPush (G : PowersChainRestrictData) (rank : ComplexCarrier) (tangent : TangentImpl)
    (integralInProof_3 : SchemeIsIntegralCondition_3) (dualInProof_4 : DerivationValuationCondition) (restrict : SubringMatrixCondition_2)
    (integralInProof_16 : PerfectFieldSmoothCurveCondition_2)
    (hMap_38 : IsHomogeneousFilterCondition) (trivSqZeroExt_12 : GeneratesIsAffineOpenCondition) (Φ : NodalFamily) (E : Type) [Field E]
    [CharZero E] (φ : Φ.ModelValuationSubringFieldAdjoinData E) (z : φ.C.X) : Φ.LocalRingCondition_2 (φ.i z) := by
  obtain ⟨χ, hy⟩ := Φ.exists_etaleChart (φ.i z)
  rw [(hMap_38 Φ).2.2 χ _ hy]
  by_contra hns
  push Not at hns
  have hgen : comapAlgebraMap φ.q = φ.i (genericPoint φ.C.X) := (restrict φ.C.X Φ.X φ.i).1
  have hzUImpl : z ∈ φ.i ⁻¹ᵁ χ.U := hy
  have hgU : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ χ.U :=
    ((genericPoint_spec φ.C.X).mem_open_set_iff (φ.i ⁻¹ᵁ χ.U).isOpen).2 ⟨z, trivial, hzUImpl⟩
  have hq : comapAlgebraMap φ.q ∈ χ.U := hgen ▸ hgU
  obtain ⟨hFinrankIdentity_11, hFinrankEqIntermediateField⟩ := trivSqZeroExt_12 Φ E φ χ.tocardCharZero
  obtain ⟨t, ρ, hR⟩ := hFinrankIdentity_11 hq
  obtain ⟨hG, haff, hsecImpl, hlift⟩ := hFinrankEqIntermediateField t ρ hR
  set intermediateFieldFrame := Algebra.adjoin E (Set.range ρ) with hR0Impl
  let k : Type := φ.C.X.residueField z
  have logHeightLeFinrank : ∃ evalIffAeval_2 : localRing z →+* k, ∀ f, evalIffAeval_2 f ≠ 0 ↔ IsUnitAt z f.1 := by
    have hupImpl : comapAlgebraMap (φ.C.X.fromSpecResidueField z) = z := Scheme.fromSpecResidueField_apply _ _
    obtain ⟨ψ, -, hψ⟩ := (dualInProof_4 φ.C.X k (φ.C.X.fromSpecResidueField z)).1
    have h : localRing z ≤ localRing (comapAlgebraMap (φ.C.X.fromSpecResidueField z)) := by rw [hupImpl]
    have hu : ∀ g, IsUnitAt (comapAlgebraMap (φ.C.X.fromSpecResidueField z)) g ↔ IsUnitAt z g := by
      rw [hupImpl]; simp
    exact ⟨ψ.comp (Subring.inclusion h), fun f => (hψ ⟨f.1, h f.2⟩).trans (hu _)⟩
  obtain ⟨evalIffAeval_2, hMvPolynomialIdentity_10⟩ := logHeightLeFinrank
  have hle : ∀ r ∈ intermediateFieldFrame, r ∈ localRing z := by
    intro r hr
    have hr' : r ∈ specialisesLeLogHeight (φ.i ⁻¹ᵁ χ.U) := by rw [← hsecImpl]; exact hr
    obtain ⟨h, a, rfl⟩ := hr'
    exact ((integralInProof_3 φ.C.X).2.2 _ h a z hzUImpl).1
  let ev : intermediateFieldFrame →+* k :=
    { toFun := fun r => evalIffAeval_2 ⟨r.1, hle r.1 r.2⟩
      map_one' := evalIffAeval_2.map_one
      map_mul' := fun x y => evalIffAeval_2.map_mul ⟨x.1, hle _ x.2⟩ ⟨y.1, hle _ y.2⟩
      map_zero' := evalIffAeval_2.map_zero
      map_add' := fun x y => evalIffAeval_2.map_add ⟨x.1, hle _ x.2⟩ ⟨y.1, hle _ y.2⟩ }
  let ρ' : χ.tocardCharZero.B →+* intermediateFieldFrame := ρ.codRestrict intermediateFieldFrame (fun a => Algebra.subset_adjoin ⟨a, rfl⟩)
  let iR : Algebra intermediateFieldFrame k := ev.toAlgebra
  let hBoundedDegreeIdentity_2 : Algebra E k := (ev.comp (algebraMap E intermediateFieldFrame)).toAlgebra
  let iMemRules : Algebra χ.tocardCharZero.B k := (ev.comp ρ').toAlgebra
  let iA : Algebra χ.tocardCharZero.A k :=
    ((ev.comp ρ').comp (algebraMap χ.tocardCharZero.A χ.tocardCharZero.B)).toAlgebra
  have : IsScalarTower E intermediateFieldFrame k := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower χ.tocardCharZero.A χ.tocardCharZero.B k := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hvan : ∀ b, algebraMap χ.tocardCharZero.B k (χ.δ b) = 0 := by
    intro b
    have hloc := (integralInProof_3 Φ.X).2.2 χ.U χ.mem (χ.δ b) _ hy
    obtain ⟨f', hvImpl, -, hu, -⟩ := (restrict φ.C.X Φ.X φ.i).2 z _ hloc.1
    obtain ⟨ψ, hψ, -⟩ := (dualInProof_4 Φ.X φ.C.field φ.q).1
    obtain ⟨_, h1⟩ := (hψ _ _).1 hvImpl
    obtain ⟨_, h2⟩ := (hψ _ _).1 (hR.2.2 (χ.δ b))
    have hf' : f' = ρ (χ.δ b) := h1.symm.trans h2
    by_contra hNeInProof
    apply hns b
    rw [← hloc.2, ← hu, hf']
    exact (hMvPolynomialIdentity_10 _).1 hNeInProof
  have hfst : ∀ x, ρ (algebraMap χ.tocardCharZero.A χ.tocardCharZero.B x) = algebraMap E φ.C.field (t x) :=
    fun x => RingHom.congr_fun hG.1 x
  have lift : ∀ d : Derivation χ.tocardCharZero.A χ.tocardCharZero.B k, ∃ D : Derivation E intermediateFieldFrame k,
      ∀ a, D (ρ' a) = d a := by
    intro d
    obtain ⟨μ, hμ⟩ := hlift (DualNumber k) (dualNumber_31 d) (by
      refine RingHom.ext fun x => TrivSqZeroExt.ext ?_ ?_
      · simp only [RingHom.comp_apply, dualNumber_31, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
          add_zero,           TrivSqZeroExt.algebraMap_eq_inl']
        exact congrArg evalIffAeval_2 (Subtype.ext (hfst x))
      · simp only [RingHom.comp_apply, dualNumber_31, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
          zero_add,           TrivSqZeroExt.algebraMap_eq_inl', Derivation.map_algebraMap])
    have hμf : ∀ r, (μ r).fst = algebraMap intermediateFieldFrame k r := by
      rintro ⟨r, hr⟩
      induction hr using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        rw [hμ a]
        simp [dualNumber_31]
        rfl
      | algebraMap r =>
        change (μ (algebraMap E intermediateFieldFrame r)).fst = _
        rw [μ.commutes]
        rfl
      | add x y hx hy ihx ihy =>
        change (μ (⟨x, hx⟩ + ⟨y, hy⟩)).fst = algebraMap intermediateFieldFrame k (⟨x, hx⟩ + ⟨y, hy⟩)
        rw [map_add, map_add, TrivSqZeroExt.fst_add, ihx, ihy]
      | mul x y hx hy ihx ihy =>
        change (μ (⟨x, hx⟩ * ⟨y, hy⟩)).fst = algebraMap intermediateFieldFrame k (⟨x, hx⟩ * ⟨y, hy⟩)
        rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, ihx, ihy]
    refine ⟨derivationInProof_114 μ hμf, fun a => ?_⟩
    change (μ ⟨ρ a, _⟩).snd = d a
    rw [hμ a]
    simp [dualNumber_31]
  obtain ⟨d, d', u, f, hNeInProof⟩ := rank _ _ χ.δ χ.functionFieldInProof_3 k hvan
  obtain ⟨D, hD⟩ := lift d
  obtain ⟨D', hD'⟩ := lift d'
  have hsmImpl := (G.dimensionInProof_17 E φ.C.field (G.dimensionInProof_2 E φ.C).1 intermediateFieldFrame
    (integralInProof_16 E φ.C _ intermediateFieldFrame haff hsecImpl)).2
  have := tangent E intermediateFieldFrame k hsmImpl D D' (ρ' u) (ρ' f)
  rw [hD, hD', hD, hD'] at this
  exact hNeInProof this

theorem rankTangent : TangentCondition_2 := by
  intro G rank tangent integralInProof_3 dualInProof_4 restrict integralInProof_16 hMap_38 trivSqZeroExt_12 Φ E _ _ φ
  have key := existsEtaleChartPush G rank tangent integralInProof_3 dualInProof_4 restrict integralInProof_16
    hMap_38 trivSqZeroExt_12 Φ E φ
  refine ⟨key, fun y hy => ?_⟩
  obtain ⟨w, hw, -⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := Φ.π) (g := φ.t) y
      (IsLocalRing.closedPoint E) hy
  have : φ.i (φ.isPullback.isoPullback.inv w) = y := by
    rw [← Scheme.Hom.comp_apply, φ.isPullback.isoPullback_inv_fst, hw]
  exact this ▸ key _

end Arithmetic.SmoothCurve.NodalFamilyLemmas
