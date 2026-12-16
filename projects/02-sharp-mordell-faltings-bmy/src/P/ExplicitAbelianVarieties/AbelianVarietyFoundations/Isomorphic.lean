import Mathlib.Order.Filter.FilterProduct
import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.SpecPrimeSpectrum
import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.SectionValue
import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.IdealAlgebraicClosure

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl.Affine

open Filter Algebra.TensorProduct
open scoped TensorProduct

def AtTopPrimeCondition_3 (Φ : ∀ (p : ℕ) [Fact p.Prime], (algebraicClosureInProof →+* PadicAlgCl p) → Prop) : Prop :=
  ∀ᶠ m in atTop, ∀ (p : ℕ) [Fact p.Prime], m < p → ∀ e, Φ p e

variable {Φ Ψ : ∀ (p : ℕ) [Fact p.Prime], (algebraicClosureInProof →+* PadicAlgCl p) → Prop}

theorem AtTopPrimeCondition_3.mono (h : AtTopPrimeCondition_3 Φ) (k : ∀ p [Fact p.Prime] e, Φ p e → Ψ p e) :
    AtTopPrimeCondition_3 Ψ :=
  Eventually.mono h fun _ h p _ hp e => k p e (h p hp e)

theorem AtTopPrimeCondition_3.depGt (h : AtTopPrimeCondition_3 Φ) (k : AtTopPrimeCondition_3 Ψ) :
    AtTopPrimeCondition_3 fun p _ e => Φ p e ∧ Ψ p e :=
  (Eventually.and h k).mono fun _ h p _ hp e => ⟨h.1 p hp e, h.2 p hp e⟩

theorem AtTopPrimeCondition_3.filterCondition (k : ∀ p [Fact p.Prime] e, Ψ p e) : AtTopPrimeCondition_3 Ψ :=
  Filter.Eventually.of_forall fun _ p _ _ e => k p e

theorem AtTopPrimeCondition_3.eventuallyAllMonoGt {J : Type} [Finite J] {Φ : J → ∀ (p : ℕ) [Fact p.Prime],
    (algebraicClosureInProof →+* PadicAlgCl p) → Prop}
    (h : ∀ j, AtTopPrimeCondition_3 (Φ j)) : AtTopPrimeCondition_3 fun p _ e => ∀ j, Φ j p e :=
  (eventually_all.2 h).mono fun _ h p _ hp e j => h j p hp e

variable {M : intermediateFieldAlgebraicClosure_2} [NumberField M]

theorem algebraMapGt_29 (z : M) :
    AtTopPrimeCondition_3 fun _ _ e => ‖e (algebraMap M algebraicClosureInProof z)‖ ≤ 1 :=
  (normLeOneInProof_20 z).mono fun _ h p _ hp e =>
    h p hp (e.comp (algebraMap M algebraicClosureInProof))

variable {R : Type} [CommRing R] [Algebra M R] {n : ℕ} (x : Fin n → R)

structure PrimePadicAlgClProductMapData {p : ℕ} [Fact p.Prime] (e : algebraicClosureInProof →+* PadicAlgCl p) (r : ℝ)
    (w w' : R →ₐ[M] algebraicClosureInProof) :
    Prop where
  left : ∀ l, ‖e (w (x l))‖ ≤ 1
  right : ∀ l, ‖e (w' (x l))‖ ≤ 1
  sub : ∀ l, ‖e (w (x l)) - e (w' (x l))‖ ≤ r

section
variable {x} {p : ℕ} [Fact p.Prime] {e : algebraicClosureInProof →+* PadicAlgCl p} {r : ℝ}
    {w w' w'' : R →ₐ[M] algebraicClosureInProof}

omit [NumberField M] in
theorem PrimePadicAlgClProductMapData.symm (h : PrimePadicAlgClProductMapData x e r w w') : PrimePadicAlgClProductMapData x e r w' w :=
  ⟨h.right, h.left, fun l => (norm_sub_rev _ _).trans_le (h.sub l)⟩

omit [NumberField M] in
theorem PrimePadicAlgClProductMapData.trans (h : PrimePadicAlgClProductMapData x e r w w')
    (k : PrimePadicAlgClProductMapData x e r w' w'') : PrimePadicAlgClProductMapData x e r w w'' :=
  ⟨h.left, k.right, fun l => by simpa using PlaceImpl.normLeC_5 (h.sub l) (k.sub l)⟩

omit [NumberField M] in
theorem PrimePadicAlgClProductMapData.reflImpl (h : PrimePadicAlgClProductMapData x e r w w') (hr : 0 ≤ r) :
    PrimePadicAlgClProductMapData x e r w w :=
  ⟨h.left, h.left, fun l => by simpa using hr⟩

theorem normLeMul_9 {a b : PadicAlgCl p} {s t : ℝ} (h : ‖a‖ ≤ s) (k : ‖b‖ ≤ t) :
    ‖a * b‖ ≤ s * t :=
  (norm_mul _ _).trans_le (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

theorem normLeR_12 {a a' b b' : PadicAlgCl p} (h1 : ‖a‖ ≤ 1) (h2 : ‖b'‖ ≤ 1)
    (h3 : ‖a - a'‖ ≤ r)
    (h4 : ‖b - b'‖ ≤ r) : ‖a * b - a' * b'‖ ≤ r := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  exact PlaceImpl.normLeC_5 (by simpa using normLeMul_9 h1 h4) (by
    simpa using normLeMul_9 h3 h2)

end

theorem normBoundInProof_205 (hx : Algebra.adjoin M (Set.range x) = ⊤) (a : R) :
    AtTopPrimeCondition_3 fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ w w' : R →ₐ[M] algebraicClosureInProof, PrimePadicAlgClProductMapData x e r w w' →
      ‖e (w a)‖ ≤ 1 ∧ ‖e (w a) - e (w' a)‖ ≤ r := by
  have ha : a ∈ Algebra.adjoin M (Set.range x) := hx ▸ trivial
  induction ha using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨l, rfl⟩ := h
    exact .filterCondition fun _ _ _ _ _ _ _ h => ⟨h.left l, h.sub l⟩
  | algebraMap c =>
    exact (algebraMapGt_29 c).mono fun _ _ _ h r hr w w' _ => by simpa [hr] using h
  | add a b _ _ ha hb =>
    refine (ha.depGt hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_add]
    exact ⟨PlaceImpl.normLeC_5 (h.1 r hr w w' k).1 (h.2 r hr w w' k).1, by
      rw [add_sub_add_comm]
      exact PlaceImpl.normLeC_5 (h.1 r hr w w' k).2 (h.2 r hr w w' k).2⟩
  | mul a b _ _ ha hb =>
    refine (ha.depGt hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_mul]
    exact ⟨by simpa using normLeMul_9 (h.1 r hr w w' k).1 (h.2 r hr w w' k).1,
      normLeR_12 (h.1 r hr w w' k).1 (h.2 r hr w' w k.symm).1 (h.1 r hr w w' k).2
        (h.2 r hr w w' k).2⟩

theorem productMapBound_2 (hx : Algebra.adjoin M (Set.range x) = ⊤)
    (s : R ⊗[M] R) : AtTopPrimeCondition_3 fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ u u' w w' : R →ₐ[M] algebraicClosureInProof, PrimePadicAlgClProductMapData x e r u u' →
      PrimePadicAlgClProductMapData x e r w w' →
      ‖e (productMap u w s)‖ ≤ 1 ∧ ‖e (productMap u w s) - e (productMap u' w' s)‖ ≤ r ∧
      ‖e (productMap u w s) - e (productMap u' w s) -
        (e (productMap u w' s) - e (productMap u' w' s))‖ ≤ r * r := by
  induction s using TensorProduct.induction_on with
  | zero => exact .filterCondition fun _ _ _ r hr _ _ _ _ _ _ => by simp [hr, mul_nonneg]
  | tmul a b =>
    refine ((normBoundInProof_205 x hx a).depGt
      (normBoundInProof_205 x hx b)).mono fun _ _ e h r hr u u' w w' k k' => ?_
    simp only [productMap_apply_tmul, map_mul]
    refine ⟨by simpa using normLeMul_9 (h.1 r hr _ _ k).1 (h.2 r hr _ _ k').1,
      normLeR_12 (h.1 r hr _ _ k).1 (h.2 r hr _ _ k'.symm).1 (h.1 r hr _ _ k).2
        (h.2 r hr _ _ k').2, ?_⟩
    convert normLeMul_9 (h.1 r hr _ _ k).2 (h.2 r hr _ _ k').2 using 2
    ring
  | add a b ha hb =>
    refine (ha.depGt hb).mono fun _ _ _ h r hr u u' w w' k k' => ?_
    obtain ⟨a1, a2, a3⟩ := h.1 r hr _ _ _ _ k k'
    obtain ⟨b1Impl, b2Impl, b3Impl⟩ := h.2 r hr _ _ _ _ k k'
    simp only [map_add]
    refine ⟨PlaceImpl.normLeC_5 a1 b1Impl, ?_, ?_⟩
    · convert PlaceImpl.normLeC_5 a2 b2Impl using 2
      ring
    · convert PlaceImpl.normLeC_5 a3 b3Impl using 2
      ring

end ExplicitBounds.AbelianVarietyImpl.Affine

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl.Affine

open CategoryTheory AlgebraicGeometry MonObj Filter Algebra.TensorProduct
open scoped TensorProduct
variable {M : intermediateFieldAlgebraicClosure_2} {A : IrredInlCondition M} (C : SpecAlgImmData A.X.hom)

def IdealSpanCondition (P : A.PointsImpl (algebraMap M algebraicClosureInProof)) (w : C.R →ₐ[M] algebraicClosureInProof) : Prop :=
  P.left = specInProof_6 (w : C.R →+* algebraicClosureInProof) ≫ C.ι

variable {C} {P P' : A.PointsImpl (algebraMap M algebraicClosureInProof)} {w w' : C.R →ₐ[M] algebraicClosureInProof}

theorem existsAlgebraMapCategory {z : C.R →+* algebraicClosureInProof} (h : P.left = specInProof_6 z ≫ C.ι) :
    ∃ w, IdealSpanCondition C P w ∧ ∀ a, w a = z a := by
  have h1 : specInProof_6 (z.comp (algebraMap M C.R)) = specInProof_6 (algebraMap M algebraicClosureInProof) := by
    rw [specIdentity_7, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (fEqG_8 h1)⟩, h, fun _ => rfl⟩

theorem IdealSpanCondition.isomorphicImpl (h : IdealSpanCondition C P w) (h' : IdealSpanCondition C P w') : w = w' :=
  AlgHom.coe_ringHom_injective (wIdentity_13 C.ι (h.symm.trans h'))

theorem IdealSpanCondition.belowEqIsLeft (h : IdealSpanCondition C P w) (h' : IdealSpanCondition C P' w') (e : ∀ l,
    w (C.x l) = w' (C.x l)) : P = P' := by
  obtain rfl : w = w' := AlgHom.ext_of_adjoin_eq_top C.gen (by rintro _ ⟨l, rfl⟩; exact e l)
  exact Over.OverMorphism.ext (h.trans h'.symm)

theorem IdealSpanCondition.pointsIdentity (h : IdealSpanCondition C P w)
    (ψ : subgroupRingAut_3 (Set.range (algebraMap M algebraicClosureInProof))) :
    ∃ w', IdealSpanCondition C (pointsInProof_8 A ψ P) w' ∧ ∀ a, w' a = ψ.1 (w a) :=
  existsAlgebraMapCategory (P := pointsInProof_8 A ψ P) (z := (ψ.1 : algebraicClosureInProof →+* algebraicClosureInProof).comp
    (w : C.R →+* algebraicClosureInProof)) (by
    rw [specIdentity_7, Category.assoc, ← show P.left = _ from h]
    rfl)

theorem existsIsLocalRingClosedPoint {J : Type} (C : J → SpecAlgImmData A.X.hom) (h : ∀ y, ∃ j,
    y ∈ Set.range (C j).ι) :
    ∃ (j : J) (ε : (C j).R →+* M), η[A.X].left = specInProof_6 ε ≫ (C j).ι := by
  obtain ⟨j, hj⟩ := h (η[A.X].left (IsLocalRing.closedPoint M))
  exact ⟨j, hEqSpec_3 (C j).ι _ hj⟩

theorem productMapIdentity_2 (C C₀ : SpecAlgImmData A.X.hom) {ε : C₀.R →+* M}
    (hε : η[A.X].left = specInProof_6 ε ≫ C₀.ι) :
    ∃ (f : C.R ⊗[M] C.R) (g : C₀.R → C.R ⊗[M] C.R) (k : C₀.R → ℕ),
      (∀ w : C.R →ₐ[M] algebraicClosureInProof, productMap w w f = 1) ∧ ∀ P P' w w', IdealSpanCondition C P w →
        IdealSpanCondition C P' w' →
        productMap w w' f ≠ 0 → ∃ u, IdealSpanCondition C₀ (P / P') u ∧
          ∀ a, u a * productMap w w' (f ^ k a) = productMap w w' (g a) := by
  let pt : ∀ {S : Type} [CommRing S] [Algebra M S], (C.R →ₐ[M] S) →
      (Over.mk (specInProof_6 (algebraMap M S)) ⟶ A.X) := fun φ =>
    Over.homMk (specInProof_6 φ.toRingHom ≫ C.ι) (by
      rw [Category.assoc, C.comp, ← specIdentity_7]
      exact congrArg specInProof_6 φ.comp_algebraMap)
  let tr : ∀ {S T : Type} [CommRing S] [Algebra M S] [CommRing T] [Algebra M T], (S →ₐ[M] T) →
      (Over.mk (specInProof_6 (algebraMap M T)) ⟶ Over.mk (specInProof_6 (algebraMap M S))) := fun φ =>
    Over.homMk (specInProof_6 φ.toRingHom) ((specIdentity_7 _ _).symm.trans
      (congrArg specInProof_6 φ.comp_algebraMap))
  have e1 : ∀ {T : Type} [CommRing T] [Algebra M T] (φ : C.R ⊗[M] C.R →ₐ[M] T),
      specInProof_6 φ.toRingHom ≫ (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left =
        (pt (φ.comp includeLeft) / pt (φ.comp includeRight)).left := fun φ => by
    have k : ∀ ρ : C.R →ₐ[M] C.R ⊗[M] C.R, tr φ ≫ pt ρ = pt (φ.comp ρ) := fun ρ =>
      Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ C.ι) (specIdentity_7 ρ.toRingHom φ.toRingHom).symm))
    rw [← k, ← k, ← GrpObj.comp_div]
    rfl
  generalize (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left = d at e1
  obtain ⟨f, h1, h2⟩ := qMemV_4 (T := C.R) («μ» :=
    (lmul' M (S := C.R)).toRingHom)
    (fun a => ⟨a ⊗ₜ 1, by simp⟩) (C₀.ι.isOpenEmbedding.isOpen_range.preimage d.continuous)
    fun q => by
      have := e1 (lmul' M)
      rw [lmul'_comp_includeLeft, lmul'_comp_includeRight, div_self', Hom.one_def, Over.comp_left,
        hε, ← Category.assoc] at this
      exact ⟨_, (congrArg (· q) this).symm⟩
  obtain ⟨g, k, h3⟩ := specDistinct C₀.ι d f h2
  refine ⟨f, g, k, fun w => ?_, fun P P' w w' hw hw' h0 => ?_⟩
  · have : productMap w w = w.comp (lmul' M) := by ext <;> simp
    rw [this]
    exact (congrArg w h1).trans (map_one w)
  · obtain ⟨z, h4, h5⟩ := h3 algebraicClosureInProof (productMap w w').toRingHom h0
    rw [e1, productMap_left, productMap_right, show pt w = P from Over.OverMorphism.ext hw.symm,
      show pt w' = P' from Over.OverMorphism.ext hw'.symm] at h4
    obtain ⟨u, h6Impl, h7⟩ := existsAlgebraMapCategory h4
    exact ⟨u, h6Impl, fun a => by rw [h7, map_pow]; exact h5 a⟩

theorem algebraMapIdentity_329 {C₀ : SpecAlgImmData A.X.hom} {ε : C₀.R →+* M}
    (hε : η[A.X].left = specInProof_6 ε ≫ C₀.ι) :
    ∃ o, IdealSpanCondition C₀ 1 o ∧ ∀ a, o a = algebraMap M algebraicClosureInProof (ε a) :=
  existsAlgebraMapCategory (P := 1) (C := C₀) (z := (algebraMap M algebraicClosureInProof).comp ε) (by
    rw [specIdentity_7, Category.assoc, ← hε]
    rfl)

variable [NumberField M]

theorem pointsGt {J : Type} [Finite J] (C : J → SpecAlgImmData A.X.hom)
    (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) :
      AtTopPrimeCondition_3 fun _ _ e => ∀ P : A.PointsImpl (algebraMap M algebraicClosureInProof),
      ∃ j w, IdealSpanCondition (C j) P w ∧ ∀ l, ‖e (w ((C j).x l))‖ ≤ 1 := by
  by_contra H
  simp only [AtTopPrimeCondition_3, eventually_atTop, not_exists, not_forall] at H
  choose m hm p hp hmp e P hP using H
  choose i hi using fun n => h ((P n).left (IsLocalRing.closedPoint algebraicClosureInProof))
  obtain ⟨i₀, h0⟩ : ∃ i₀, ∀ᶠ n in hyperfilter ℕ, i n = i₀ := by
    simpa [Filter.Eventually] using (Ultrafilter.finite_biUnion_mem_iff (f := hyperfilter ℕ)
      (is := Set.univ)
      (s := fun j => {n | i n = j}) Set.finite_univ).1 (univ_mem' fun n => by simp)
  obtain ⟨n₀, hn₀⟩ := h0.exists
  have h1 : ∀ n, ∃ w : (C i₀).R →ₐ[M] algebraicClosureInProof, i n = i₀ → IdealSpanCondition (C i₀) (P n) w :=
    fun n => by
    by_cases k : i n = i₀
    · obtain ⟨z, hz⟩ := hEqSpec_3 (C i₀).ι (P n).left (k ▸ hi n)
      exact (existsAlgebraMapCategory hz).imp fun w hw _ => hw.1
    · obtain ⟨z, hz⟩ := hEqSpec_3 (C i₀).ι (P n₀).left (hn₀ ▸ hi n₀)
      exact (existsAlgebraMapCategory hz).imp fun w _ k' => (k k').elim
  choose w hw using h1
  let z : (C i₀).R →+* Germ (hyperfilter ℕ : Filter ℕ) algebraicClosureInProof :=
    (Germ.coeRingHom _).comp (RingHom.pi fun n => (w n : (C i₀).R →+* algebraicClosureInProof))
  have hz : ∀ a, z a = ((fun n => w n a : ℕ → algebraicClosureInProof) : Germ _ algebraicClosureInProof) := fun _ => rfl
  let O : ValuationSubring (Germ (hyperfilter ℕ : Filter ℕ) algebraicClosureInProof) :=
    { carrier := {y | ∃ v : ℕ → algebraicClosureInProof, (v : Germ _ algebraicClosureInProof) = y ∧ ∀ᶠ n in hyperfilter ℕ,
      ‖e n (v n)‖ ≤ 1}
      one_mem' := ⟨1, rfl, .of_forall fun n => by simp⟩
      zero_mem' := ⟨0, rfl, .of_forall fun n => by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a * b, rfl, (ha.and hb).mono fun n k => by simpa using normLeMul_9 k.1 k.2⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a + b, rfl, (ha.and hb).mono fun n k => by
          simpa using PlaceImpl.normLeC_5 k.1 k.2⟩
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
    obtain ⟨b, hb⟩ := eventually_atTop.1 (algebraMapGt_29 c)
    refine ((eventually_ge_atTop b).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn => ?_
    rw [AlgHom.commutes]
    exact hb _ (hn.trans (hm n)) _ (hmp n) _
  obtain ⟨Q, hQ⟩ :=
    pEqSpec A.X.hom O ((z.comp (algebraMap M _)).codRestrict O h2)
    (specInProof_6 z ≫ (C i₀).ι) (by rw [Category.assoc, (C i₀).comp, ← specIdentity_7]; rfl)
  obtain ⟨j, hj⟩ := h (Q (IsLocalRing.closedPoint O))
  obtain ⟨v, hvImpl⟩ := hEqSpec_3 (C j).ι Q hj
  rw [hvImpl, ← Category.assoc, ← specIdentity_7] at hQ
  obtain ⟨f, h3, h4⟩ := qMemV_2
    ((C j).ι.isOpenEmbedding.isOpen_range.preimage (C i₀).ι.continuous)
    (q := PrimeSpectrum.comap z (IsLocalRing.closedPoint _))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint _)) hQ).symm⟩
  obtain ⟨g, k, h5⟩ := specDistinct (C j).ι (C i₀).ι f h4
  have h6Impl : z f ≠ 0 := fun k => h3 (by
    change z f ∈ IsLocalRing.maximalIdeal _
    rw [k]
    exact zero_mem _)
  obtain ⟨v', h7, h8Impl⟩ := h5 _ z h6Impl
  obtain rfl := wIdentity_13 _ (hQ.symm.trans h7)
  choose y y1Impl y2 using fun l => (v ((C j).x l)).2
  have h9Impl : ∀ l, ∀ᶠ n in hyperfilter ℕ, y l n * w n f ^ k ((C j).x l) = w n (g ((C j).x l)) :=
    fun l => Germ.coe_eq.1 ((congrArg (· * z f ^ k ((C j).x l)) (y1Impl l)).trans (h8Impl ((C j).x l)))
  have h10Impl : ∀ᶠ n in hyperfilter ℕ, w n f ≠ 0 :=
    Ultrafilter.eventually_not.2 fun k => h6Impl (Germ.coe_eq.2 k)
  obtain ⟨n, ⟨k1Impl, k2Impl⟩, k3, k4⟩ :=
    ((h0.and h10Impl).and ((eventually_all.2 h9Impl).and (eventually_all.2 y2))).exists
  obtain ⟨u, k5, k6⟩ := h5 algebraicClosureInProof (w n : (C i₀).R →+* algebraicClosureInProof) k2Impl
  obtain ⟨u', frameInProof_6, frameInProof_7⟩ := existsAlgebraMapCategory ((hw n k1Impl).trans k5)
  refine hP n j u' ⟨frameInProof_6, fun l => ?_⟩
  rw [frameInProof_7, mul_right_cancel₀ (pow_ne_zero _ k2Impl) ((k6 _).trans (k3 l).symm)]
  exact k4 l

end ExplicitBounds.AbelianVarietyImpl.Affine

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl.Affine

open CategoryTheory AlgebraicGeometry MonObj Filter Algebra.TensorProduct
open scoped TensorProduct
variable {M : intermediateFieldAlgebraicClosure_2} [NumberField M] {A : IrredInlCondition M} (C : SpecAlgImmData A.X.hom)
    {C₀ : SpecAlgImmData A.X.hom} {ε : C₀.R →+* M}
  (hε : η[A.X].left = specInProof_6 ε ≫ C₀.ι) {o : C₀.R →ₐ[M] algebraicClosureInProof} (h1 : IdealSpanCondition C₀ 1 o)
  (h2 : ∀ a, o a = algebraMap M algebraicClosureInProof (ε a))
include hε h2

theorem productMapIdentity_3 :
    ∃ F H : Fin C₀.n → C.R ⊗[M] C.R, AtTopPrimeCondition_3 fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', IdealSpanCondition C P w → IdealSpanCondition C P' w' → PrimePadicAlgClProductMapData C.x e r w w' → ∃ u,
      IdealSpanCondition C₀ (P / P') u ∧ ∀ l,
      ‖e (productMap w w' (F l)) - 1‖ ≤ r ∧ (e (u (C₀.x l)) - e (o (C₀.x l))) *
        e (productMap w w' (F l)) = e (productMap w w' (H l)) := by
  obtain ⟨f, g, k, h3, h4⟩ := productMapIdentity_2 C C₀ hε
  refine ⟨fun l => f ^ k (C₀.x l),
    fun l => g (C₀.x l) - algebraMap M _ (ε (C₀.x l)) * f ^ k (C₀.x l),
    ((productMapBound_2 C.x C.gen f).depGt
      (AtTopPrimeCondition_3.eventuallyAllMonoGt fun l =>
      productMapBound_2 C.x C.gen (f ^ k (C₀.x l)))).mono
      fun p _ e h r tendstoGtAtTop r1 P P' w w' k1Impl k2Impl k3 => ?_⟩
  have h5 := (h.1 r tendstoGtAtTop _ _ _ _ (k3.reflImpl tendstoGtAtTop) k3.symm).2.1
  obtain ⟨u, h6Impl, h7⟩ := h4 P P' w w' k1Impl k2Impl fun h0 => by
    rw [h0, h3, map_zero, map_one, zero_sub, norm_neg, norm_one] at h5
    exact h5.not_gt r1
  refine ⟨u, h6Impl, fun l => ⟨?_, ?_⟩⟩
  · have := (h.2 l r tendstoGtAtTop _ _ _ _ (k3.reflImpl tendstoGtAtTop) k3.symm).2.1
    rwa [map_pow (productMap w w), h3, one_pow, map_one] at this
  · rw [map_sub, map_mul, AlgHom.commutes, ← h2, ← h7, ← map_sub, ← map_mul, sub_mul]

include h1

theorem depGtGenLe : AtTopPrimeCondition_3 fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', IdealSpanCondition C P w → IdealSpanCondition C P' w' →
    PrimePadicAlgClProductMapData C.x e r w w' → ∃ u, IdealSpanCondition C₀ (P / P') u ∧
      PrimePadicAlgClProductMapData C₀.x e r u o := by
  obtain ⟨F, H, h3⟩ := productMapIdentity_3 C hε h2
  refine (h3.depGt ((AtTopPrimeCondition_3.eventuallyAllMonoGt fun l =>
    productMapBound_2 C.x C.gen (H l)).depGt
    (AtTopPrimeCondition_3.eventuallyAllMonoGt fun l =>
      algebraMapGt_29 (ε (C₀.x l))))).mono fun p _ e h r tendstoGtAtTop r1 P P' w w' k1Impl k2Impl k3 =>
        ?_
  obtain ⟨u, h4, h5⟩ := h.1 r tendstoGtAtTop r1 P P' w w' k1Impl k2Impl k3
  obtain ⟨u', h6Impl, h7⟩ := h.1 r tendstoGtAtTop r1 P P w w k1Impl k1Impl (k3.reflImpl tendstoGtAtTop)
  obtain rfl := h1.isomorphicImpl (div_self' P ▸ h6Impl)
  have h8Impl : ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l))‖ ≤ r := fun l => by
    have k4 := (h.2.1 l r tendstoGtAtTop _ _ _ _ (k3.reflImpl tendstoGtAtTop) k3.symm).2.1
    have k5 : ‖e (productMap w w' (F l))‖ = 1 := by
      rw [PlaceImpl.normIdentity_15 (a := (1 : PadicAlgCl p))
        (by rw [norm_sub_rev, norm_one]; exact (h5 l).1.trans_lt r1), norm_one]
    rwa [← (h7 l).2, sub_self, zero_mul, sub_zero, ← (h5 l).2, norm_mul, k5,
      _root_.mul_one] at k4
  have h9Impl : ∀ l, ‖e (o (C₀.x l))‖ ≤ 1 := fun l => (h2 _).symm ▸ h.2.2 l
  exact ⟨u, h4, fun l => by
    simpa using PlaceImpl.normLeC_5 ((h8Impl l).trans r1.le) (h9Impl l), h9Impl, h8Impl⟩

omit C in
theorem normLeMul_13 : AtTopPrimeCondition_3 fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w' u, IdealSpanCondition C₀ P w →
    IdealSpanCondition C₀ P' w' → IdealSpanCondition C₀ (P / P') u → PrimePadicAlgClProductMapData C₀.x e r w o →
      PrimePadicAlgClProductMapData C₀.x e r w' o →
    PrimePadicAlgClProductMapData C₀.x e r u o → ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l)) -
      (e (w (C₀.x l)) - e (w' (C₀.x l)))‖ ≤ r * r := by
  obtain ⟨F, H, h3⟩ := productMapIdentity_3 C₀ hε h2
  refine (h3.depGt (AtTopPrimeCondition_3.eventuallyAllMonoGt fun l =>
    productMapBound_2 C₀.x C₀.gen (H l))).mono
    fun p _ e h r tendstoGtAtTop r1 P P' w w' u k1Impl k2Impl k3 k4 k5 k6 l => ?_
  obtain ⟨_, a1, a2⟩ := h.1 r tendstoGtAtTop r1 P P' w w' k1Impl k2Impl (k4.trans k5.symm)
  obtain ⟨_, b1Impl, b2Impl⟩ := h.1 r tendstoGtAtTop r1 P 1 w o k1Impl h1 k4
  obtain ⟨_, c1, c2⟩ := h.1 r tendstoGtAtTop r1 P' 1 w' o k2Impl h1 k5
  obtain ⟨_, d1, d2⟩ := h.1 r tendstoGtAtTop r1 P' P' w' w' k2Impl k2Impl (k5.reflImpl tendstoGtAtTop)
  obtain rfl := k3.isomorphicImpl a1
  obtain rfl := k1Impl.isomorphicImpl (div_one P ▸ b1Impl)
  obtain rfl := k2Impl.isomorphicImpl (div_one P' ▸ c1)
  obtain rfl := h1.isomorphicImpl (div_self' P' ▸ d1)
  have s1 := (h.2 l r tendstoGtAtTop _ _ _ _ k4 k5).2.2
  have s2 := (h.2 l r tendstoGtAtTop _ _ _ _ k5 k5).2.2
  convert PlaceImpl.normLeC_7 (PlaceImpl.normLeC_5 (PlaceImpl.normLeC_7
    (PlaceImpl.normLeC_7 s1 s2) (normLeMul_9 (k6.sub l) (a2 l).1))
    (normLeMul_9 (k4.sub l) (b2Impl l).1)) (normLeMul_9 (k5.sub l) (c2 l).1) using 2
  linear_combination (a2 l).2 - (b2Impl l).2 + (c2 l).2 - (d2 l).2

omit C in
theorem qEqOne :
    AtTopPrimeCondition_3 fun p _ e => ∀ Q u, IdealSpanCondition C₀ Q u → ∀ r < 1,
    PrimePadicAlgClProductMapData C₀.x e r u o →
    ∀ N : ℕ, N.Coprime p → Q ^ N = 1 → Q = 1 := by
  refine ((depGtGenLe C₀ hε h1 h2).depGt
    (normLeMul_13 hε h1 h2)).mono
    fun p hp e h Q u k1Impl r₀ r1 k2Impl N hN hQ => ?_
  obtain ⟨r, hr⟩ : ∃ r, r = ‖fun l => e (u (C₀.x l)) - e (o (C₀.x l))‖ := ⟨_, rfl⟩
  have tendstoGtAtTop : 0 ≤ r := hr ▸ norm_nonneg _
  have r2 : r < 1 := hr ▸ (pi_norm_lt_iff one_pos).2 fun l => (k2Impl.sub l).trans_lt r1
  have k3 : PrimePadicAlgClProductMapData C₀.x e r u o := ⟨k2Impl.left, k2Impl.right, fun l => hr ▸ norm_le_pi_norm
    (fun l => e (u (C₀.x l)) - e (o (C₀.x l))) l⟩
  have key : ∀ n : ℕ, ∃ v, IdealSpanCondition C₀ (Q⁻¹ ^ n) v ∧ PrimePadicAlgClProductMapData C₀.x e r v o ∧ ∀ l,
      ‖e (v (C₀.x l)) - e (o (C₀.x l)) + n * (e (u (C₀.x l)) - e (o (C₀.x l)))‖ ≤ r * r := by
    intro n
    induction n with
    | zero => exact ⟨o, h1, k3.symm.reflImpl tendstoGtAtTop, fun l => by simpa using mul_nonneg tendstoGtAtTop tendstoGtAtTop⟩
    | succ n ih =>
      obtain ⟨v, a1, a2, a3⟩ := ih
      obtain ⟨v', b1Impl, b2Impl⟩ := h.1 r tendstoGtAtTop r2 _ _ _ _ a1 k1Impl (a2.trans k3.symm)
      refine ⟨v', by rwa [pow_succ, ← div_eq_mul_inv], b2Impl, fun l => ?_⟩
      convert PlaceImpl.normLeC_5 (h.2 r tendstoGtAtTop r2 _ _ _ _ _ a1 k1Impl b1Impl a2 k3 b2Impl l) (a3 l) using 2
      push_cast
      ring
  obtain ⟨v, a1, -, a3⟩ := key N
  rw [inv_pow, hQ, inv_one] at a1
  obtain rfl := h1.isomorphicImpl a1
  have hN' : ‖(N : PadicAlgCl p)‖ = 1 := (IsUltrametricDist.norm_natCast_le_one _ _).antisymm
    (not_lt.1 fun k =>
      hp.out.coprime_iff_not_dvd.1 hN.symm (EmbeddingInProof.padicAlgClIff_2.1 k))
  have h3 : r ≤ r * r := hr.trans_le ((pi_norm_le_iff_of_nonneg (mul_nonneg tendstoGtAtTop tendstoGtAtTop)).2 fun l => by
    simpa [hN'] using a3 l)
  have h4 : r = 0 := by nlinarith
  exact k1Impl.belowEqIsLeft h1 fun l => e.injective (sub_eq_zero.1 (norm_le_zero_iff.1 (h4 ▸ k3.sub l)))

omit C hε h1 h2 in
theorem pointsGtDepGt : NumberFieldPrimeCondition_15 := by
  intro M _ A
  obtain ⟨J, _, C, hC⟩ := rangeMembership_10 A.X.hom
  obtain ⟨j₀, ε, hε⟩ := existsIsLocalRingClosedPoint C hC
  obtain ⟨o, h1, h2⟩ := algebraMapIdentity_329 hε
  obtain ⟨m, hm⟩ :=
    ((pointsGt C hC).depGt ((AtTopPrimeCondition_3.eventuallyAllMonoGt fun j =>
    depGtGenLe (C j) hε h1 h2).depGt
    (qEqOne hε h1 h2))).exists
  refine ⟨m, fun p _ e hp N hN ψ hψ hI P hP => ?_⟩
  obtain ⟨k1Impl, k2Impl, k3⟩ := hm p hp e
  obtain ⟨j, w, a1, a2⟩ := k1Impl P
  obtain ⟨w', b1Impl, b2Impl⟩ := a1.pointsIdentity ⟨ψ, hψ⟩
  have c1 : ∀ l, ‖e (w' ((C j).x l)) - e (w ((C j).x l))‖ < 1 := fun l => by
    simpa [b2Impl] using hI _ (a2 l)
  have c2 := (pi_norm_lt_iff one_pos).2 c1
  obtain ⟨u, d1, d2⟩ := k2Impl j _ (norm_nonneg _) c2 _ _ _ _ b1Impl a1
    ⟨fun l => by simpa using PlaceImpl.normLeC_5 (c1 l).le (a2 l), a2, norm_le_pi_norm
      fun l => e (w' ((C j).x l)) - e (w ((C j).x l))⟩
  exact (nullConditionIffPoints ⟨ψ, hψ⟩).2 (div_eq_one.1 (k3 _ u d1 _ c2 d2 N hN
    (by rw [div_pow, ← map_pow, hP, map_one, div_one])))

end ExplicitBounds.AbelianVarietyImpl.Affine

end
