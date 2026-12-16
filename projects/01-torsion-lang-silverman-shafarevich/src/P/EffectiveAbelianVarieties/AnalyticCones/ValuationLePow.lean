import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.EtaleCoordinates
import P.EffectiveAbelianVarieties.AnalyticCones.FilterIff

namespace AlgebraicNumberSetting.OpenPartialHomeomorphClosedPointTheory

open CategoryTheory AlgebraicGeometry MonObj MulLeProductMapTheory Filter Topology TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F R S T : Type} [Field F] [CommRing R] [Algebra F R] [CommRing S] [Algebra F S] [CommRing T]
  [Algebra F T] {X Y : Over (Spec (.of F))}

variable (F R) in
noncomputable abbrev overSpec_2 : Over (Spec (.of F)) := Over.mk (aevalIdentity_2 (algebraMap F R))

noncomputable def algebraicIndependentEqZero (φ : R →ₐ[F] S) : overSpec_2 F S ⟶ overSpec_2 F R :=
  Over.homMk (aevalIdentity_2 φ.toRingHom) ((aevalIdentityIdentity_19 _ _).symm.trans (congrArg aevalIdentity_2 φ.comp_algebraMap))

theorem computableGt_17 (φ : R →ₐ[F] S) (ψ : S →ₐ[F] T) : algebraicIndependentEqZero (ψ.comp φ) = algebraicIndependentEqZero ψ ≫ algebraicIndependentEqZero φ :=
  Over.OverMorphism.ext (aevalIdentityIdentity_19 φ.toRingHom ψ.toRingHom)

noncomputable abbrev natDegreeEqQ (h : overSpec_2 F R ⟶ X) : Spec (.of R) ⟶ X.left := h.left

theorem algebraMapIdentity_62 (θ : overSpec_2 F R ⟶ X) {P : overSpec_2 F S ⟶ X} {z : R →+* S} (h : natDegreeEqQ P = aevalIdentity_2 z ≫ natDegreeEqQ θ) :
    ∃ w : R →ₐ[F] S, P = algebraicIndependentEqZero w ≫ θ ∧ ∀ a, w a = z a := by
  have h0 : natDegreeEqQ θ ≫ X.hom = aevalIdentity_2 (algebraMap F R) := Over.w θ
  have h1 : aevalIdentity_2 (z.comp (algebraMap F R)) = aevalIdentity_2 (algebraMap F S) := by
    rw [aevalIdentityIdentity_19, ← h0, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (fEqG_5 h1)⟩, Over.OverMorphism.ext h, fun _ => rfl⟩

theorem pIdentity_12 {Ω : Type} [Field Ω] [Algebra F Ω] (P : overSpec_2 F Ω ⟶ X) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra F R) (θ : overSpec_2 F R ⟶ X) (_ : IsOpenImmersion (natDegreeEqQ θ))
      (w : R →ₐ[F] Ω), P = algebraicIndependentEqZero w ≫ θ := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := natDegreeEqQ P (IsLocalRing.closedPoint Ω)) trivial
  obtain ⟨a, ha⟩ := existsExpMatrix (R := F) (S := R) (θ ≫ X.hom)
  let _ := a.toAlgebra
  obtain ⟨z, hz⟩ := secEqVolume (R := R) θ _ hy
  obtain ⟨w, hw, -⟩ := algebraMapIdentity_62 (R := R) (Over.homMk θ ha) hz
  exact ⟨R, _, _, _, ‹_›, w, hw⟩

variable [Algebra F ℂ]

theorem detLog (θ : overSpec_2 F R ⟶ X) [IsOpenImmersion (natDegreeEqQ θ)] (h : overSpec_2 F S ⟶ X) {Ω : Type} [Field Ω]
    {z₀ : S →+* Ω} {w₀ : R →+* Ω} (e : aevalIdentity_2 z₀ ≫ natDegreeEqQ h = aevalIdentity_2 w₀ ≫ natDegreeEqQ θ) :
    ∃ (f : S) (g : R → S) (k : R → ℕ), z₀ f ≠ 0 ∧ (∀ a, w₀ a * z₀ f ^ k a = z₀ (g a)) ∧
      ∀ z : S →ₐ[F] ℂ, z f ≠ 0 → ∃ w, algebraicIndependentEqZero z ≫ h = algebraicIndependentEqZero w ≫ θ ∧ ∀ a, w a = z (g a) / z f ^ k a := by
  obtain ⟨f, h1, h2⟩ := qMemV_3 ((natDegreeEqQ θ).isOpenEmbedding.isOpen_range.preimage (natDegreeEqQ h).continuous)
    (q := PrimeSpectrum.comap z₀ (IsLocalRing.closedPoint Ω))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint Ω)) e).symm⟩
  obtain ⟨g, k, h3⟩ := localizationAwayMap (natDegreeEqQ θ) (natDegreeEqQ h) f h2
  have h0 : z₀ f ≠ 0 := fun e => h1 (Ideal.mem_comap.2 (e ▸ Ideal.zero_mem _))
  refine ⟨f, g, k, h0, ?_, fun z hz => ?_⟩
  · obtain ⟨w, h4, h5⟩ := h3 Ω z₀ h0
    rwa [wIdentity_12 _ (e.symm.trans h4)]
  · obtain ⟨w, h4, h5⟩ := h3 ℂ z.toRingHom hz
    obtain ⟨u, h6Impl, h7⟩ := algebraMapIdentity_62 θ (P := algebraicIndependentEqZero z ≫ h) h4
    exact ⟨u, h6Impl, fun a => by rw [h7, eq_div_iff (pow_ne_zero _ hz)]; exact h5 a⟩

scoped instance : TopologicalSpace (overSpec_2 F ℂ ⟶ X) where
  IsOpen U := ∀ (R : Type) [CommRing R] [Algebra F R] (h : overSpec_2 F R ⟶ X),
    IsOpen ((fun w : R →ₐ[F] ℂ => algebraicIndependentEqZero w ≫ h) ⁻¹' U)
  isOpen_univ _ _ _ _ := isOpen_univ
  isOpen_inter _ _ h1 h2 R _ _ h := (h1 R h).inter (h2 R h)
  isOpen_sUnion s hs R _ _ h := by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun t ht => hs t ht R h

theorem continuousGt_13 (h : overSpec_2 F R ⟶ X) : Continuous fun w : R →ₐ[F] ℂ => algebraicIndependentEqZero w ≫ h :=
  ⟨fun _ hU => hU R h⟩

theorem continuousInProof_28 {Z : Type} [TopologicalSpace Z] {c : (overSpec_2 F ℂ ⟶ X) → Z}
    (hc : ∀ (R : Type) [CommRing R] [Algebra F R] (h : overSpec_2 F R ⟶ X),
      Continuous fun w : R →ₐ[F] ℂ => c (algebraicIndependentEqZero w ≫ h)) : Continuous c :=
  ⟨fun _ hU R _ _ h => hU.preimage (hc R h)⟩

theorem continuousGt_44 (φ : X ⟶ Y) : Continuous fun P : overSpec_2 F ℂ ⟶ X => P ≫ φ :=
  continuousInProof_28 fun _ _ _ h => by simpa only [Category.assoc] using continuousGt_13 (h ≫ φ)

theorem isOpenEmbeddingGt (θ : overSpec_2 F R ⟶ X) [IsOpenImmersion (natDegreeEqQ θ)] :
    IsOpenEmbedding fun w : R →ₐ[F] ℂ => algebraicIndependentEqZero w ≫ θ := by
  have inj : Function.Injective fun w : R →ₐ[F] ℂ => algebraicIndependentEqZero w ≫ θ := fun w w' e =>
    AlgHom.coe_ringHom_injective (wIdentity_12 (natDegreeEqQ θ) (congrArg natDegreeEqQ e))
  refine .of_continuous_injective_isOpenMap (continuousGt_13 θ) inj fun V hV S _ _ h => ?_
  rw [isOpen_iff_mem_nhds]
  rintro z₀ ⟨w₀, hw, e⟩
  obtain ⟨f, g, k, h0, -, h1⟩ := detLog θ h (congrArg natDegreeEqQ e.symm)
  have := Nonempty.intro w₀
  choose! W h2 h3 using h1
  have h4 : ∀ᶠ z in 𝓝 z₀, z f ≠ 0 := (continuousGt_8 f).continuousAt.eventually_ne h0
  have h5 : Tendsto W (𝓝 z₀) (𝓝 w₀) := filterIff.2 fun a => by
    rw [inj (e.trans (h2 z₀ h0)), h3 z₀ h0]
    exact (((continuousGt_8 (g a)).tendsto z₀).div (((continuousGt_8 f).tendsto z₀).pow _)
      (pow_ne_zero _ h0)).congr' (h4.mono fun z hz => (h3 z hz a).symm)
  filter_upwards [h4, h5.eventually (hV.mem_nhds hw)] with z h6Impl h7
  exact ⟨W z, h7, (h2 z h6Impl).symm⟩

theorem mulEqProductMap [MonObj X] (θ : overSpec_2 F R ⟶ X) (κ : overSpec_2 F S ⟶ X) (u : R →ₐ[F] ℂ) (w : S →ₐ[F] ℂ) :
    (algebraicIndependentEqZero u ≫ θ) * (algebraicIndependentEqZero w ≫ κ) =
      algebraicIndependentEqZero (productMap u w) ≫ ((algebraicIndependentEqZero includeLeft ≫ θ) * (algebraicIndependentEqZero includeRight ≫ κ)) := by
  rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← computableGt_17, ← computableGt_17,
    Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right]

theorem continuousGtProductMap_2 : Continuous fun x : (R →ₐ[F] ℂ) × (S →ₐ[F] ℂ) => productMap x.1 x.2 :=
  supIdentity.continuous_iff.2 (continuous_pi fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simpa using continuous_const
    | tmul a b => exact ((continuousGt_8 a).comp continuous_fst).mul ((continuousGt_8 b).comp continuous_snd)
    | add a b h k => exact (h.add k).congr fun x => (map_add _ _ _).symm)

instance [GrpObj X] : IsTopologicalGroup (overSpec_2 F ℂ ⟶ X) where
  continuous_inv := continuousGt_44 _
  continuous_mul := continuous_iff_continuousAt.2 fun ⟨P, Q⟩ => by
    obtain ⟨R, _, _, θ, _, u, rfl⟩ := pIdentity_12 P
    obtain ⟨S, _, _, κ, _, w, rfl⟩ := pIdentity_12 Q
    refine (((isOpenEmbeddingGt θ).prodMap (isOpenEmbeddingGt κ)).continuousAt_iff (x := (u, w))).1
      (Continuous.continuousAt ?_)
    exact ((continuousGt_13 _).comp continuousGtProductMap_2).congr fun x => (mulEqProductMap θ κ x.1 x.2).symm

section
variable {α : Type} (𝒰 : Ultrafilter α)

local notation "E" => Germ (𝒰 : Filter α) ℂ

noncomputable def idealIdentity : (α → ℂ) →+* E := Germ.coeRingHom _

noncomputable def valuationLePow : ValuationSubring E where
  carrier := {x | ∃ a C, x = idealIdentity 𝒰 a ∧ ∀ᶠ j in 𝒰, ‖a j‖ ≤ C}
  mul_mem' := by
    rintro _ _ ⟨a, C, rfl, h⟩ ⟨b, D, rfl, k⟩
    exact ⟨a * b, C * D, by simp, (h.and k).mono fun j h => norm_mul_le_of_le h.1 h.2⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, C, rfl, h⟩ ⟨b, D, rfl, k⟩
    exact ⟨a + b, C + D, by simp, (h.and k).mono fun j h => norm_add_le_of_le h.1 h.2⟩
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, C, rfl, h⟩
    exact ⟨-a, C, by simp, by simpa using h⟩
  mem_or_inv_mem' x := by
    obtain ⟨a, rfl⟩ : ∃ a, idealIdentity 𝒰 a = x := Quotient.mk''_surjective x
    exact (Ultrafilter.eventually_or.1 (Eventually.of_forall fun j => le_total ‖a j‖ 1)).imp
      (fun h => ⟨a, 1, rfl, h⟩) fun h => ⟨a⁻¹, 1, rfl, h.mono fun j h => by
        simpa using inv_le_one_of_one_le₀ h⟩

theorem valuedLeMultiplicative (W : α → R →ₐ[F] ℂ) (h : ∀ a, ∃ C, ∀ᶠ t in 𝒰, ‖W t a‖ ≤ C) :
    ∃ o, Tendsto W 𝒰 (𝓝 o) := by
  have : ∀ a, ∃ c, Tendsto (fun t => W t a) 𝒰 (𝓝 c) := fun a => by
    obtain ⟨C, hC⟩ := h a
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds
      (𝒰.map fun t => W t a) (le_principal_iff.2 (hC.mono fun _ => mem_closedBall_zero_iff.2))
    exact ⟨c, hc⟩
  choose o ho using this
  exact ⟨{ toFun := o
           map_one' := tendsto_nhds_unique (ho 1) (by simp)
           map_mul' := fun a b => tendsto_nhds_unique (ho _) (by simpa using (ho a).mul (ho b))
           map_zero' := tendsto_nhds_unique (ho 0) (by simp)
           map_add' := fun a b => tendsto_nhds_unique (ho _) (by simpa using (ho a).add (ho b))
           commutes' := fun c => tendsto_nhds_unique (ho _) (by simp) }, filterIff.2 ho⟩

end

theorem existsValuationSubringAlgebraMap_2 [IsProper X.hom] : CompactSpace (overSpec_2 F ℂ ⟶ X) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨J, _, C, hC⟩ := mvPolynomialNeEqn X.hom
  let θ : ∀ j, overSpec_2 F (C j).R ⟶ X := fun j => Over.homMk (C j).«ι» (C j).comp
  have im : ∀ j, IsOpenImmersion (natDegreeEqQ (θ j)) := fun j => (C j).imm
  obtain ⟨j, hj⟩ := (Ultrafilter.eventually_exists_iff (f := 𝒰)
    (P := fun j P => ∃ w, P = algebraicIndependentEqZero w ≫ θ j)).1 (.of_forall fun P => by
      obtain ⟨j, hj⟩ := hC (natDegreeEqQ P (IsLocalRing.closedPoint ℂ))
      obtain ⟨z, hz⟩ := secEqVolume _ _ hj
      exact ⟨j, (algebraMapIdentity_62 (θ j) hz).imp fun _ h => h.1⟩)
  obtain ⟨-, w₀, -⟩ := hj.exists
  have := Nonempty.intro w₀
  choose! W hW using fun (P : overSpec_2 F ℂ ⟶ X) (h : ∃ w, P = algebraicIndependentEqZero w ≫ θ j) => h
  let z := (idealIdentity 𝒰).comp (RingHom.pi fun P => (W P).toRingHom)
  have hz : ∀ a, z a = idealIdentity 𝒰 fun P => W P a := fun _ => rfl
  obtain ⟨Q, hQ⟩ := exists_liftImpl X.hom (valuationLePow 𝒰) ((z.comp (algebraMap F _)).codRestrict _ fun c =>
    ⟨_, ‖algebraMap F ℂ c‖, hz _, by simp⟩) (aevalIdentity_2 z ≫ (C j).«ι») (by
      rw [Category.assoc, (C j).comp, ← aevalIdentityIdentity_19]; rfl)
  obtain ⟨k, hk⟩ := hC (Q (IsLocalRing.closedPoint (valuationLePow 𝒰)))
  obtain ⟨u, rfl⟩ := secEqVolume _ _ hk
  rw [← Category.assoc, ← aevalIdentityIdentity_19] at hQ
  obtain ⟨f, g, n, h0, h1, h2⟩ := detLog (θ k) (θ j) hQ
  have h3 : ∀ᶠ P in 𝒰, W P f ≠ 0 := Ultrafilter.eventually_not.2 fun h => h0 (Germ.coe_eq.2 h)
  obtain ⟨P₀, p0⟩ := h3.exists
  have := (h2 _ p0).nonempty
  choose! V v1 v2 using h2
  obtain ⟨o, ho⟩ := valuedLeMultiplicative 𝒰 (fun P => V (W P)) fun a => by
    obtain ⟨b, D, e, hb⟩ := (u a).2
    have h4 : idealIdentity 𝒰 b * z f ^ n a = z (g a) := e ▸ h1 a
    rw [hz, hz, ← map_pow, ← map_mul] at h4
    refine ⟨D, ?_⟩
    filter_upwards [h3, hb, Germ.coe_eq.1 h4] with P p1 p2 p3Impl
    rwa [v2 _ p1, ← p3Impl, Pi.mul_apply, Pi.pow_apply, mul_div_cancel_right₀ _ (pow_ne_zero _ p1)]
  refine ⟨_, trivial, (((continuousGt_13 (θ k)).tendsto o).comp ho).congr' (f₂ := id) ?_⟩
  filter_upwards [hj, h3] with P p1 p2
  exact ((hW P p1).trans (v1 _ p2)).symm

end AlgebraicNumberSetting.OpenPartialHomeomorphClosedPointTheory
