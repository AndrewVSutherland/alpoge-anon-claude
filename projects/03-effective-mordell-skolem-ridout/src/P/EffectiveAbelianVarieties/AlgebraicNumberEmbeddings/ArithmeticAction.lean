import P.EffectiveAbelianVarieties.AnalyticCones.ArithmeticAction
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.EtaleCoordinates
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.MulLeProductMap

namespace AlgebraicNumberSetting.MulLeProductMapTheory

open CategoryTheory AlgebraicGeometry MonObj Filter PadicAlgClNormedFieldTheory Algebra.TensorProduct
open scoped TensorProduct
variable {M : snocLast} {A : OverSpecGrpGaloisData M} (C : EtaleCoordinates A.X.hom)

def InlCondition (P : A.MvPolynomialAevalCondition (algebraMap M AlgebraicNumbers)) (w : C.R →ₐ[M] AlgebraicNumbers) : Prop :=
  P.left = aevalIdentity_2 (w : C.R →+* AlgebraicNumbers) ≫ C.ι

variable {C} {P P' : A.MvPolynomialAevalCondition (algebraMap M AlgebraicNumbers)} {w w' : C.R →ₐ[M] AlgebraicNumbers}

theorem algebraMapIdentity_62 {z : C.R →+* AlgebraicNumbers} (h : P.left = aevalIdentity_2 z ≫ C.ι) :
    ∃ w, InlCondition C P w ∧ ∀ a, w a = z a := by
  have h1 : aevalIdentity_2 (z.comp (algebraMap M C.R)) = aevalIdentity_2 (algebraMap M AlgebraicNumbers) := by
    rw [aevalIdentityIdentity_19, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (fEqG_5 h1)⟩, h, fun _ => rfl⟩

theorem InlCondition.isomorphicImpl (h : InlCondition C P w) (h' : InlCondition C P w') : w = w' :=
  AlgHom.coe_ringHom_injective (wIdentity_12 C.ι (h.symm.trans h'))

theorem InlCondition.eq (h : InlCondition C P w) (h' : InlCondition C P' w') (e : ∀ l, w (C.x l) = w' (C.x l)) : P = P' := by
  obtain rfl : w = w' := AlgHom.ext_of_adjoin_eq_top C.gen (by rintro _ ⟨l, rfl⟩; exact e l)
  exact Over.OverMorphism.ext (h.trans h'.symm)

theorem InlCondition.arithmeticActionImpl (h : InlCondition C P w) (ψ : submoduleMatrix_2 (Set.range (algebraMap M AlgebraicNumbers))) :
    ∃ w', InlCondition C (MkLeftMkHomTheory.arithmeticActionImpl A ψ P) w' ∧ ∀ a, w' a = ψ.1 (w a) :=
  algebraMapIdentity_62 (P := MkLeftMkHomTheory.arithmeticActionImpl A ψ P) (z := (ψ.1 : AlgebraicNumbers →+* AlgebraicNumbers).comp (w : C.R →+* AlgebraicNumbers)) (by
    rw [aevalIdentityIdentity_19, Category.assoc, ← show P.left = _ from h]
    rfl)

theorem aevalIdentityIdentity_93 {J : Type} (C : J → EtaleCoordinates A.X.hom) (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) :
    ∃ (j : J) (ε : (C j).R →+* M), η[A.X].left = aevalIdentity_2 ε ≫ (C j).ι := by
  obtain ⟨j, hj⟩ := h (η[A.X].left (IsLocalRing.closedPoint M))
  exact ⟨j, secEqVolume (C j).ι _ hj⟩

theorem aevalIdentity_200 (C C₀ : EtaleCoordinates A.X.hom) {ε : C₀.R →+* M} (hε : η[A.X].left = aevalIdentity_2 ε ≫ C₀.ι) :
    ∃ (f : C.R ⊗[M] C.R) (g : C₀.R → C.R ⊗[M] C.R) (k : C₀.R → ℕ),
      (∀ w : C.R →ₐ[M] AlgebraicNumbers, productMap w w f = 1) ∧ ∀ P P' w w', InlCondition C P w → InlCondition C P' w' →
        productMap w w' f ≠ 0 → ∃ u, InlCondition C₀ (P / P') u ∧
          ∀ a, u a * productMap w w' (f ^ k a) = productMap w w' (g a) := by
  let pt : ∀ {S : Type} [CommRing S] [Algebra M S], (C.R →ₐ[M] S) →
      (Over.mk (aevalIdentity_2 (algebraMap M S)) ⟶ A.X) := fun φ =>
    Over.homMk (aevalIdentity_2 φ.toRingHom ≫ C.ι) (by
      rw [Category.assoc, C.comp, ← aevalIdentityIdentity_19]
      exact congrArg aevalIdentity_2 φ.comp_algebraMap)
  let tr : ∀ {S T : Type} [CommRing S] [Algebra M S] [CommRing T] [Algebra M T], (S →ₐ[M] T) →
      (Over.mk (aevalIdentity_2 (algebraMap M T)) ⟶ Over.mk (aevalIdentity_2 (algebraMap M S))) := fun φ =>
    Over.homMk (aevalIdentity_2 φ.toRingHom) ((aevalIdentityIdentity_19 _ _).symm.trans (congrArg aevalIdentity_2 φ.comp_algebraMap))
  have e1 : ∀ {T : Type} [CommRing T] [Algebra M T] (φ : C.R ⊗[M] C.R →ₐ[M] T),
      aevalIdentity_2 φ.toRingHom ≫ (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left =
        (pt (φ.comp includeLeft) / pt (φ.comp includeRight)).left := fun φ => by
    have k : ∀ ρ : C.R →ₐ[M] C.R ⊗[M] C.R, tr φ ≫ pt ρ = pt (φ.comp ρ) := fun ρ =>
      Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ C.ι) (aevalIdentityIdentity_19 ρ.toRingHom φ.toRingHom).symm))
    rw [← k, ← k, ← GrpObj.comp_div]
    rfl
  generalize (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left = d at e1
  obtain ⟨f, h1, h2⟩ := qMemV (T := C.R) («μ» := (lmul' M (S := C.R)).toRingHom)
    (fun a => ⟨a ⊗ₜ 1, by simp⟩) (C₀.ι.isOpenEmbedding.isOpen_range.preimage d.continuous)
    fun q => by
      have := e1 (lmul' M)
      rw [lmul'_comp_includeLeft, lmul'_comp_includeRight, div_self', Hom.one_def, Over.comp_left,
        hε, ← Category.assoc] at this
      exact ⟨_, (congrArg (· q) this).symm⟩
  obtain ⟨g, k, h3⟩ := localizationAwayMap C₀.ι d f h2
  refine ⟨f, g, k, fun w => ?_, fun P P' w w' hw hw' h0 => ?_⟩
  · have : productMap w w = w.comp (lmul' M) := by ext <;> simp
    rw [this]
    exact (congrArg w h1).trans (map_one w)
  · obtain ⟨z, h4, h5⟩ := h3 AlgebraicNumbers (productMap w w').toRingHom h0
    rw [e1, productMap_left, productMap_right, show pt w = P from Over.OverMorphism.ext hw.symm,
      show pt w' = P' from Over.OverMorphism.ext hw'.symm] at h4
    obtain ⟨u, h6Impl, h7⟩ := algebraMapIdentity_62 h4
    exact ⟨u, h6Impl, fun a => by rw [h7, map_pow]; exact h5 a⟩

theorem repEqOne {C₀ : EtaleCoordinates A.X.hom} {ε : C₀.R →+* M} (hε : η[A.X].left = aevalIdentity_2 ε ≫ C₀.ι) :
    ∃ o, InlCondition C₀ 1 o ∧ ∀ a, o a = algebraMap M AlgebraicNumbers (ε a) :=
  algebraMapIdentity_62 (P := 1) (C := C₀) (z := (algebraMap M AlgebraicNumbers).comp ε) (by
    rw [aevalIdentityIdentity_19, Category.assoc, ← hε]
    rfl)

variable [NumberField M]

theorem algebraMapGt_24 {J : Type} [Finite J] (C : J → EtaleCoordinates A.X.hom)
    (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) : AtTopPrimeCondition_2 fun _ _ e => ∀ P : A.MvPolynomialAevalCondition (algebraMap M AlgebraicNumbers),
      ∃ j w, InlCondition (C j) P w ∧ ∀ l, ‖e (w ((C j).x l))‖ ≤ 1 := by
  by_contra H
  simp only [AtTopPrimeCondition_2, eventually_atTop, not_exists, not_forall] at H
  choose m hm p hp hmp e P hP using H
  choose i hi using fun n => h ((P n).left (IsLocalRing.closedPoint AlgebraicNumbers))
  obtain ⟨i₀, h0⟩ : ∃ i₀, ∀ᶠ n in hyperfilter ℕ, i n = i₀ := by
    simpa [Filter.Eventually] using (Ultrafilter.finite_biUnion_mem_iff (f := hyperfilter ℕ) (is := Set.univ)
      (s := fun j => {n | i n = j}) Set.finite_univ).1 (univ_mem' fun n => by simp)
  obtain ⟨n₀, hn₀⟩ := h0.exists
  have h1 : ∀ n, ∃ w : (C i₀).R →ₐ[M] AlgebraicNumbers, i n = i₀ → InlCondition (C i₀) (P n) w := fun n => by
    by_cases k : i n = i₀
    · obtain ⟨z, hz⟩ := secEqVolume (C i₀).ι (P n).left (k ▸ hi n)
      exact (algebraMapIdentity_62 hz).imp fun w hw _ => hw.1
    · obtain ⟨z, hz⟩ := secEqVolume (C i₀).ι (P n₀).left (hn₀ ▸ hi n₀)
      exact (algebraMapIdentity_62 hz).imp fun w _ k' => (k k').elim
  choose w hw using h1
  let z : (C i₀).R →+* Germ (hyperfilter ℕ : Filter ℕ) AlgebraicNumbers :=
    (Germ.coeRingHom _).comp (RingHom.pi fun n => (w n : (C i₀).R →+* AlgebraicNumbers))
  have hz : ∀ a, z a = ((fun n => w n a : ℕ → AlgebraicNumbers) : Germ _ AlgebraicNumbers) := fun _ => rfl
  let O : ValuationSubring (Germ (hyperfilter ℕ : Filter ℕ) AlgebraicNumbers) :=
    { carrier := {y | ∃ v : ℕ → AlgebraicNumbers, (v : Germ _ AlgebraicNumbers) = y ∧ ∀ᶠ n in hyperfilter ℕ, ‖e n (v n)‖ ≤ 1}
      one_mem' := ⟨1, rfl, .of_forall fun n => by simp⟩
      zero_mem' := ⟨0, rfl, .of_forall fun n => by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a * b, rfl, (ha.and hb).mono fun n k => by simpa using mul_le' k.1 k.2⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a + b, rfl, (ha.and hb).mono fun n k => by simpa using add_memInProof k.1 k.2⟩
      neg_mem' := by
        rintro _ ⟨a, rfl, ha⟩
        exact ⟨-a, rfl, ha.mono fun n k => by simpa using k⟩
      mem_or_inv_mem' := fun y => by
        induction y using Germ.inductionOn with | h a => ?_
        refine (Ultrafilter.em (hyperfilter ℕ) fun n => ‖e n (a n)‖ ≤ 1).imp
          (fun k => ⟨a, rfl, k⟩) fun k => ⟨a⁻¹, rfl, k.mono fun n k => ?_⟩
        simpa using inv_le_one_of_one_le₀ (not_le.1 k).le }
  have h2 : ∀ c : M, (z.comp (algebraMap M _)) c ∈ O := fun c => by
    refine ⟨_, (hz _).symm, ?_⟩
    obtain ⟨b, hb⟩ := eventually_atTop.1 (algebraMapGt_16 c)
    refine ((eventually_ge_atTop b).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn => ?_
    rw [AlgHom.commutes]
    exact hb _ (hn.trans (hm n)) _ (hmp n) _
  obtain ⟨Q, hQ⟩ := exists_liftImpl A.X.hom O ((z.comp (algebraMap M _)).codRestrict O h2)
    (aevalIdentity_2 z ≫ (C i₀).ι) (by rw [Category.assoc, (C i₀).comp, ← aevalIdentityIdentity_19]; rfl)
  obtain ⟨j, hj⟩ := h (Q (IsLocalRing.closedPoint O))
  obtain ⟨v, hvImpl⟩ := secEqVolume (C j).ι Q hj
  rw [hvImpl, ← Category.assoc, ← aevalIdentityIdentity_19] at hQ
  obtain ⟨f, h3, h4⟩ := qMemV_3
    ((C j).ι.isOpenEmbedding.isOpen_range.preimage (C i₀).ι.continuous)
    (q := PrimeSpectrum.comap z (IsLocalRing.closedPoint _))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint _)) hQ).symm⟩
  obtain ⟨g, k, h5⟩ := localizationAwayMap (C j).ι (C i₀).ι f h4
  have h6Impl : z f ≠ 0 := fun k => h3 (by
    change z f ∈ IsLocalRing.maximalIdeal _
    rw [k]
    exact zero_mem _)
  obtain ⟨v', h7, h8Impl⟩ := h5 _ z h6Impl
  obtain rfl := wIdentity_12 _ (hQ.symm.trans h7)
  choose y y1Impl y2 using fun l => (v ((C j).x l)).2
  have h9Impl : ∀ l, ∀ᶠ n in hyperfilter ℕ, y l n * w n f ^ k ((C j).x l) = w n (g ((C j).x l)) :=
    fun l => Germ.coe_eq.1 ((congrArg (· * z f ^ k ((C j).x l)) (y1Impl l)).trans (h8Impl ((C j).x l)))
  have h10Impl : ∀ᶠ n in hyperfilter ℕ, w n f ≠ 0 :=
    Ultrafilter.eventually_not.2 fun k => h6Impl (Germ.coe_eq.2 k)
  obtain ⟨n, ⟨k1Impl, k2Impl⟩, k3, k4⟩ :=
    ((h0.and h10Impl).and ((eventually_all.2 h9Impl).and (eventually_all.2 y2))).exists
  obtain ⟨u, k5, k6⟩ := h5 AlgebraicNumbers (w n : (C i₀).R →+* AlgebraicNumbers) k2Impl
  obtain ⟨u', frameInProof_6, frameInProof_7⟩ := algebraMapIdentity_62 ((hw n k1Impl).trans k5)
  refine hP n j u' ⟨frameInProof_6, fun l => ?_⟩
  rw [frameInProof_7, mul_right_cancel₀ (pow_ne_zero _ k2Impl) ((k6 _).trans (k3 l).symm)]
  exact k4 l

end AlgebraicNumberSetting.MulLeProductMapTheory
