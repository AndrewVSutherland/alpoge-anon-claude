import P.EffectiveAbelianVarieties.ComputableUniformBounds.ValuationComputableCondition
import P.EffectiveAbelianVarieties.CoordinateChartHeights.NumberFieldDimCondition
import P.EffectiveAbelianVarieties.AnalyticCones.FinInf
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.PIdentity

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory IntermediateField CategoryTheory AlgebraicGeometry Limits

def RingHomAlgebraMapCondition : Prop := ∀ (K : snocLast) (A : OverSpecGrpGaloisData K) (P : MatrixMvPolynomialMatrixZeroLocus A), (∀ s : DualCondition K, s • P = P) →
  ∃ Q : Pt A (RingHom.id K), Pt.map A (algebraMap K AlgebraicNumbers) rfl Q = P

def NumberFieldDimCondition_14 : Prop := ∀ g n : ℕ, n ≠ 0 → ∃ (K : snocLast) (_ : NumberField K) (A : OverSpecGrpGaloisData K), dim A = g ∧
  {P : Pt A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * g) : ℕ)

def PullbackCondition : Prop := ∀ g ≠ 0, ∀ t, ∃ d, ¬ NumberFieldFinrankCondition_37 g d t

theorem fixSpec : RingHomAlgebraMapCondition := by
  intro K A P fix
  obtain ⟨x⟩ : Nonempty (Spec (.of AlgebraicNumbers)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (TopologicalSpace.Opens.mem_top (P.xIdentity_2 x))
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.xIdentity_2 (by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]))
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.xIdentity_2 := ha ▸ IsOpenImmersion.lift_fac ..
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K AlgebraicNumbers) := Spec.map_injective (by
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact Over.w P.hom)
  have mem (z : R) : a z ∈ K := AlgebraicNumberSetting.OverIndepCondition.aMemRange K fun s => by
    have k : specMapImpl (s.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ P.xIdentity_2 = P.xIdentity_2 := congrArg Pt.xIdentity_2 (fix s)
    rw [← e, ← Category.assoc, cancel_mono, ← Spec.map_comp] at k
    exact congrArg (fun f : R ⟶ .of AlgebraicNumbers => f z) (Spec.map_injective k)
  let c : R ⟶ .of K := CommRingCat.ofHom (a.hom.codRestrict K mem)
  refine ⟨Additive.ofMul (Over.homMk (Spec.map c ≫ j) ?_), Pt.ext ?_⟩
  · refine (Category.assoc ..).trans ?_
    rw [← hb, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun y =>
      Subtype.ext (congrArg (fun f : CommRingCat.of K ⟶ .of AlgebraicNumbers => f y) hab)))
  · change specMapImpl (algebraMap K AlgebraicNumbers) ≫ Spec.map c ≫ j = P.xIdentity_2
    rw [← e, ← Category.assoc, ← Spec.map_comp]
    rfl

section
variable {K L R : Type} [Field K] [Field L] [CommRing R] (j : K →+* L) (A : OverSpecGrpGaloisData K) (i : L →+* R)

noncomputable def subalgebraInProof_59 : OverSpecGrpGaloisData L where
  X := (Over.pullback (specMapImpl j)).obj A.X
  grp := ((Over.pullback (specMapImpl j)).mapGrp.obj ⟨A.X⟩).grp
  proper := inferInstanceAs (IsProper (pullback.snd A.X.hom (specMapImpl j)))
  integral := inferInstanceAs (GeometricallyIntegral (pullback.snd A.X.hom (specMapImpl j)))

theorem xIdentityIdentity_4 : ∃ u : Pt A (i.comp j) ≃+ Pt (subalgebraInProof_59 j A) i,
    ∀ P, (u P).xIdentity_2 ≫ pullback.fst A.X.hom (specMapImpl j) = P.xIdentity_2 := by
  have comp : specMapImpl (i.comp j) = specMapImpl i ≫ specMapImpl j := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let v : spec i ⟶ (Over.pullback (specMapImpl j)).obj (spec (i.comp j)) :=
    Over.homMk (pullback.lift (𝟙 _) (specMapImpl i) ((Category.id_comp _).trans comp)) (pullback.lift_snd ..)
  let u : Pt A (i.comp j) →+ Pt (subalgebraInProof_59 j A) i :=
    .mk' (fun P => Additive.ofMul (v ≫ (Over.pullback (specMapImpl j)).map P.hom)) fun P Q =>
      (congrArg (v ≫ ·) (Functor.map_mul (Over.pullback (specMapImpl j)) P.hom Q.hom)).trans
        (MonObj.comp_mul (M := (subalgebraInProof_59 j A).X) ..)
  have fst (P) : (u P).xIdentity_2 ≫ pullback.fst A.X.hom (specMapImpl j) = P.xIdentity_2 := by
    change (pullback.lift (𝟙 _) (specMapImpl i) _ ≫ pullback.lift _ _ _) ≫ _ = _
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
    rfl
  refine ⟨.ofBijective u ⟨fun P Q e => Pt.ext (by rw [← fst P, e, fst]), fun Q =>
    ⟨Additive.ofMul (Over.homMk (Q.xIdentity_2 ≫ pullback.fst A.X.hom (specMapImpl j)) ?_),
      Pt.ext (pullback.hom_ext (fst _) ((Over.w (Pt.hom _)).trans (Over.w Q.hom).symm))⟩⟩, fst⟩
  refine (Category.assoc ..).trans ((congrArg (Q.xIdentity_2 ≫ ·) pullback.condition).trans ((Category.assoc ..).symm.trans ?_))
  exact (congrArg (· ≫ specMapImpl j) (Over.w Q.hom)).trans comp.symm

end

theorem encardEqDim {K : snocLast} (A : OverSpecGrpGaloisData K) {n : ℕ} (n₀ : n ≠ 0) :
    {P : MatrixMvPolynomialMatrixZeroLocus A | n • P = 0}.encard = (n ^ (2 * dim A) : ℕ) := by
  have e : {P : MatrixMvPolynomialMatrixZeroLocus A | n • P = 0}.ncard = n ^ (2 * dim A) :=
    (ChartsAndUniformization.finInf K ⟨A.X, A.grp, A.proper, A.integral⟩ n n₀).2
  rw [← e, (Set.finite_of_ncard_ne_zero (e.trans_ne (pow_ne_zero _ n₀))).cast_ncard_eq]

theorem ringHomEqDim {K : snocLast} (A : OverSpecGrpGaloisData K) {n : ℕ} (n₀ : n ≠ 0)
    (fix : ∀ P : MatrixMvPolynomialMatrixZeroLocus A, n • P = 0 → ∀ s : DualCondition K, s • P = P) :
    {P : Pt A (RingHom.id K) | n • P = 0}.encard = (n ^ (2 * dim A) : ℕ) := by
  let f : Pt A (RingHom.id K) →+ MatrixMvPolynomialMatrixZeroLocus A := Pt.map A (algebraMap K AlgebraicNumbers) rfl
  have inj : Function.Injective f := AllData.injectiveInProof_3 ⟨A.X, A.grp, A.proper, A.integral⟩ (i := RingHom.id K)
    (i' := algebraMap K AlgebraicNumbers) (algebraMap K AlgebraicNumbers) rfl
  rw [← encardEqDim A n₀, ← inj.encard_image]
  refine congrArg _ (Set.Subset.antisymm ?_ fun P hP => ?_)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [Set.mem_ofPred, ← map_nsmul, hQ, map_zero]
  · obtain ⟨Q, rfl⟩ : ∃ Q, f Q = P := fixSpec K A P (fix P hP)
    exact ⟨Q, inj (by rw [map_nsmul, hP, map_zero]), rfl⟩

theorem grpProper_4 : NumberFieldDimCondition_14 := by
  intro g n n₀
  obtain ⟨K, _, A, -, -, -, -, -, -, rfl, -⟩ := keyFiniteEmpty g
  obtain ⟨Z, hZImpl⟩ := AllData.E3.pIdentity_2 (X := ⟨A.X, A.grp, A.proper, A.integral⟩)
    (Set.finite_of_encard_eq_coe (encardEqDim A n₀))
  have : FiniteDimensional ℚ (adjoin ℚ (Z : Set AlgebraicNumbers)) :=
    finiteDimensional_adjoin fun x _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  let L : snocLast := K ⊔ adjoin ℚ (Z : Set AlgebraicNumbers)
  have : FiniteDimensional ℚ L := finiteDimensional_sup _ _
  let j : K →+* L := (inclusion (le_sup_left : K ≤ L)).toRingHom
  obtain ⟨u, hu⟩ : ∃ u : MatrixMvPolynomialMatrixZeroLocus A ≃+ MatrixMvPolynomialMatrixZeroLocus (subalgebraInProof_59 j A), _ := xIdentityIdentity_4 j A (algebraMap L AlgebraicNumbers)
  have zero {m : ℕ} {P} : m • u P = 0 ↔ m • P = 0 := by rw [← map_nsmul, u.map_eq_zero_iff]
  have statement_eq_proof_type : dim (subalgebraInProof_59 j A) = dim A := by
    have e := encardEqDim (subalgebraInProof_59 j A) two_ne_zero
    rw [← u.surjective.image_preimage {P | 2 • P = 0}, u.injective.encard_image,
      show u ⁻¹' {P | 2 • P = 0} = {P | 2 • P = 0} from Set.ext fun _ => zero, encardEqDim A two_ne_zero,
      Nat.cast_inj, Nat.pow_right_inj one_lt_two] at e
    omega
  refine ⟨L, {}, subalgebraInProof_59 j A, statement_eq_proof_type, statement_eq_proof_type ▸ ringHomEqDim _ n₀ (u.surjective.forall.2 fun P hP s => ?_)⟩
  have fix : specMapImpl (s.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ P.xIdentity_2 = P.xIdentity_2 := congrArg AllData.Pt.xIdentity_2
    (hZImpl ⟨s.1, fun z hz => s.2 z ((le_sup_left : K ≤ L) hz)⟩
      (fun z hz => s.2 z ((le_sup_right : _ ≤ L) (subset_adjoin _ _ hz))) P (zero.1 hP))
  refine Pt.ext (pullback.hom_ext ?_ ((Over.w (Pt.hom _)).trans (Over.w (Pt.hom _)).symm))
  exact ((Category.assoc (specMapImpl (s.1 : AlgebraicNumbers →+* AlgebraicNumbers)) _ _).trans
    (congrArg (specMapImpl (s.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ ·) (hu P))).trans (fix.trans (hu P).symm)

theorem grpProperSuccNeZero : PullbackCondition := by
  intro g g₀ t
  obtain ⟨K, _, A, hA, e⟩ := grpProper_4 g (t + 1) t.succ_ne_zero
  refine ⟨Module.finrank ℚ K, fun h =>
    (Nat.le_self_pow (mul_ne_zero two_ne_zero g₀) (t + 1)).not_gt (Nat.lt_succ_of_le ?_)⟩
  exact Nat.cast_le.1 (e.symm.trans_le ((Set.encard_le_encard fun P hP =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, t.succ_pos, hP⟩).trans (h K A le_rfl hA.le).1))

end ExplicitAbelianVarieties
