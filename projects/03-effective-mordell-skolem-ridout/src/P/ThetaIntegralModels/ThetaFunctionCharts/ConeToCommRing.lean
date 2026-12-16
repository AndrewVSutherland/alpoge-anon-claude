module
public import P.ThetaNullHeights.SiegelMatrices.ConeCondition
public import P.ThetaIntegralModels.ThetaFunctionCharts.InjectiveInjectiveAlgebraMapMinor
public import P.ThetaIntegralModels.ThetaFunctionCharts.IteratedPreimageEqSum
public import P.ThetaIntegralModels.ThetaFunctionCharts.Subalgebra2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Arithmetic.MatrixConditionSubmonoidSingleData Arithmetic.CharZeroOpensCondition TensorProduct

section coneInProof_58

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

instance (h : B) : CommRing (localizationAwayMap K h) := Subalgebra.toCommRing _
instance (h : B) : Algebra B (localizationAwayMap K h) := Subalgebra.algebra _
instance (h : B) : Algebra (localizationAwayMap K h) K := Subalgebra.toAlgebra _
instance [CharZero K] : CommRing (subalgebraInProof_31 B K) := Subalgebra.toCommRing _
instance [CharZero K] : Algebra B (subalgebraInProof_31 B K) := Subalgebra.algebra _
instance [CharZero K] : Algebra (subalgebraInProof_31 B K) K := Subalgebra.toAlgebra _
instance (y : ι → K) (c : ι) : CommRing (chartImpl B y c) := Subalgebra.toCommRing _
instance (y : ι → K) (c : ι) : Algebra B (chartImpl B y c) := Subalgebra.algebra _

variable (B) in
def SmoothChartCondition_2 (y : ι → K) : Prop := ∀ c, Algebra.Smooth B (chartImpl B y c)

end coneInProof_58

variable {g M : ℕ}



def coneInProof_33 (g : ℕ) : FractionRingSubalgebraOpensCarrier g →+* SubalgebraOpensCarrier g := fractionRingSubalgebraOpens g

theorem algebraMapIdentity_482 (F : subalgebraOpens g) :
    coneInProof_33 g (algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F) = subalgebraOpens_7 g F := by
  change fractionRingSubalgebraOpens g (algebraMap (subalgebraOpens g) (FractionRing (subalgebraOpens g)) F) = _
  rw [fractionRingSubalgebraOpens, IsFractionRing.lift_algebraMap]
  rfl

theorem algebraMapIdentity_215 (z : ℂ) :
    coneInProof_33 g (algebraMap ℂ (FractionRingSubalgebraOpensCarrier g) z) = algebraMap ℂ (SubalgebraOpensCarrier g) z := by
  change coneInProof_33 g (algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (algebraMap ℂ (subalgebraOpens g) z)) = _
  rw [algebraMapIdentity_482, AlgHom.commutes]

def derivationInProof_129 {O B B' : Type} [CommRing O] [CommRing B] [CommRing B'] [Algebra O B] [Algebra O B']
    (e : B ≃ₐ[O] B') (D : Derivation O B B) : Derivation O B' B' where
  toFun b := e (D (e.symm b))
  map_add' a b := by simp
  map_smul' r b := by simp
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change e (D (e.symm (a * b))) = a * e (D (e.symm b)) + b * e (D (e.symm a))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

def letIToRingHom_2 {O B B' σ : Type} [CommRing O] [CommRing B] [CommRing B'] [Algebra O B] [Algebra O B']
    [Fintype σ] [DecidableEq σ] {f : σ → B} {W : B} (e : B ≃ₐ[O] B') (F : PDerivationLifts.PartDerivationExpandOnFunData O f W)
    {f' : σ → B'} {W' : B'} (hf : ∀ i, e (f i) = f' i) (hW : e W = W') : PDerivationLifts.PartDerivationExpandOnFunData O f' W' := by
  letI : Algebra B B' := e.toRingHom.toAlgebra
  haveI : IsScalarTower O B B' := IsScalarTower.of_algebraMap_eq fun o => (e.commutes o).symm
  refine
    { part := fun i => derivationInProof_129 e (F.part i)
      hPartIdentity := fun i j => ?_
      expand := fun b => ?_ }
  · change e (F.part i (e.symm (f' j))) = _
    rw [← hf j, AlgEquiv.symm_apply_apply, F.hPartIdentity]
    split_ifs <;> simp [hW]
  · have h := congrArg (KaehlerDifferential.map O O B B') (F.expand (e.symm b))
    rw [LinearMap.map_smul, KaehlerDifferential.map_D, map_sum] at h
    simp only [LinearMap.map_smul, KaehlerDifferential.map_D] at h
    have hb : algebraMap B B' (e.symm b) = b := e.apply_symm_apply b
    rw [hb] at h
    rw [← hW]
    refine (algebraMap_smul B' W _).trans (h.trans (Finset.sum_congr rfl fun i _ => ?_))
    rw [← hf i, ← algebraMap_smul B' (F.part i (e.symm b))]
    rfl

theorem valueEqZero_1233 {K : Type} [Field K] [CharZero K] (σ : K →+* K) (S : Finset ℕ) :
    ∀ v : ℕ → K, (∀ m ∈ S, σ (v m) = 2 ^ m * v m) → ∑ m ∈ S, v m = 0 → ∀ m ∈ S, v m = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    intro v hvImpl hs
    rw [Finset.sum_insert ha] at hs
    have hS : ∑ m ∈ S, v m = -v a := by linear_combination hs
    have hu := ih (fun m => ((2 : K) ^ m - 2 ^ a) * v m) (fun m hm => by
        rw [map_mul, hvImpl m (Finset.mem_insert_of_mem hm)]
        simp only [map_sub, map_pow, map_ofNat]
        ring) (by
        have h1 : σ (∑ m ∈ S, v m) = ∑ m ∈ S, 2 ^ m * v m := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun m hm => hvImpl m (Finset.mem_insert_of_mem hm)
        have h2 : σ (v a) = 2 ^ a * v a := hvImpl a (Finset.mem_insert_self a S)
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← h1, hS, map_neg, h2]
        ring)
    have hS0 : ∀ m ∈ S, v m = 0 := fun m hm => by
      have charZeroSubEqZero : m ≠ a := fun h => ha (h ▸ hm)
      have h2 : (2 : K) ^ m - 2 ^ a ≠ 0 := by
        rw [sub_ne_zero]
        intro h
        exact charZeroSubEqZero (Nat.pow_right_injective le_rfl (by exact_mod_cast h))
      exact (mul_eq_zero.1 (hu m hm)).resolve_left h2
    have hva : v a = 0 := by
      rw [Finset.sum_eq_zero hS0] at hS
      linear_combination hS
    intro m hm
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact hva
    · exact hS0 m hm

theorem idealEqTop_12 {R A A' ι : Type} [CommRing R] [CommRing A] [CommRing A'] [Algebra R A]
    [Algebra R A'] (e : A ≃ₐ[R] A') (v : ι → R)
    (h : Ideal.span (Set.range fun i => algebraMap R A (v i)) = ⊤) :
    Ideal.span (Set.range fun i => algebraMap R A' (v i)) = ⊤ := by
  have h' := congrArg (Ideal.map e) h
  rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h'
  simpa [Function.comp_def, AlgEquiv.commutes] using h'

def InjectiveInjectiveAlgebraMapMinor.injectiveSubtype_3 {c : ℕ} {B : Type} [CommRing B] [Algebra B (SubalgebraOpensCarrier g)] (b : InjectiveInjectiveAlgebraMapMinor g M c B) :
    InjectiveInjectiveAlgebraMapMinor g M c (subalgebraInProof_31 B (SubalgebraOpensCarrier g)) where
  injective := Subtype.val_injective
  mem_range x := by
    obtain ⟨n, y, hn, hy⟩ := (subalgebraIffAlgebraMap B (SubalgebraOpensCarrier g)).1 x.2
    obtain ⟨z, hz⟩ := b.mem_range y
    refine ⟨z / (n : FractionRing (subalgebraOpens g)), ?_⟩
    have hn' : (n : SubalgebraOpensCarrier g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    rw [map_div₀, map_natCast, hz, ← hy]
    change _ = x.1
    field_simp
  isUnitInProof_5 := by
    have h := b.isUnitInProof_5.map (algebraMap B (subalgebraInProof_31 B (SubalgebraOpensCarrier g)))
    rwa [map_ofNat] at h
  root := algebraMap B _ b.root
  hAlgebraMapIdentity_3 := b.hAlgebraMapIdentity_3
  null a := algebraMap B _ (b.null a)
  hAlgebraMapEqSubalgebraOpens a := b.hAlgebraMapEqSubalgebraOpens a
  minor E := algebraMap B _ (b.minor E)
  hAlgebraMapEqVolume E := b.hAlgebraMapEqVolume E
  hIdealEqTop := by
    rw [show Set.range (fun E => algebraMap B (subalgebraInProof_31 B (SubalgebraOpensCarrier g)) (b.minor E)) =
      algebraMap B _ '' Set.range b.minor from Set.range_comp _ _, ← Ideal.map_span, b.hIdealEqTop, Ideal.map_top]
  hIdealEqTop_2 s := by
    rw [show (fun a => algebraMap B (subalgebraInProof_31 B (SubalgebraOpensCarrier g)) (b.null a)) '' {a | ArithmeticAbelianHeightsCondition_16 a s} =
      algebraMap B _ '' (b.null '' {a | ArithmeticAbelianHeightsCondition_16 a s}) from Set.image_comp _ _ _, ← Ideal.map_span,
      b.hIdealEqTop_2 s, Ideal.map_top]

namespace ConeConeFrameData

variable (T : ConeConeFrameData g M)

def coneInProof_41 : T.cone.subalgebraInProof_17 →+* SubalgebraOpensCarrier g :=
  Ideal.Quotient.lift T.cone.I ((fractionRingSubalgebraOpens g).comp T.ρ) fun G hG => by
    rw [← T.hRingHomEqCone, RingHom.mem_ker] at hG
    exact (congrArg (fractionRingSubalgebraOpens g) hG).trans (map_zero _)

instance : Algebra T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) := T.coneInProof_41.toAlgebra

theorem algebraMapIdentity_76 (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 G) = fractionRingSubalgebraOpens g (T.ρ G) := rfl

theorem injectiveAlgebraMap_2 : Function.Injective (algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hx' : fractionRingSubalgebraOpens g (T.ρ G) = 0 := hx
  have hG : T.ρ G = 0 := (map_eq_zero_iff _ (fractionRingSubalgebraOpens g).injective).1 hx'
  exact Ideal.Quotient.eq_zero_iff_mem.2 (T.hRingHomEqCone ▸ RingHom.mem_ker.2 hG)

theorem algebraMapIdentity_151 (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 G) = coneInProof_33 g (T.ρ G) := rfl

theorem algebraMapIdentity_528 (G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    coneInProof_33 g (T.ρ G) = algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 G) := rfl

theorem algebraMapNeZero_11 (k : Fin T.r) :
    algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.ch k)) ≠ 0 :=
  (map_ne_zero_iff _ T.injectiveAlgebraMap_2).2 fun h => T.hConeNotMem k (Ideal.Quotient.eq_zero_iff_mem.1 h)

def polynomialMvPolynomial_5 (N : ℕ) (k : Fin T.r) : T.cone.subalgebraInProof_17 := T.cone.zMod_22 (C (N : ℤ) * T.ch k)

theorem algebraMapIdentity_110 (N : ℕ) (k : Fin T.r) :
    algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.polynomialMvPolynomial_5 N k) =
      (N : SubalgebraOpensCarrier g) * algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.ch k)) := by
  rw [polynomialMvPolynomial_5, show T.cone.zMod_22 (C (N : ℤ) * T.ch k) = T.cone.zMod_22 (C (N : ℤ)) * T.cone.zMod_22 (T.ch k)
    from map_mul _ _ _, map_mul]
  congr 1
  have h := eq_intCast ((algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g)).comp
    ((Ideal.Quotient.mk T.cone.I).comp (C : ℤ →+* MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ))) (N : ℤ)
  rw [RingHom.comp_apply, RingHom.comp_apply, Int.cast_natCast] at h
  exact h

theorem valueNeZero_68 {N : ℕ} (hN : 0 < N) (k : Fin T.r) : T.polynomialMvPolynomial_5 N k ≠ 0 := by
  intro h
  have h' := congrArg (algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g)) h
  rw [algebraMapIdentity_110, map_zero] at h'
  exact mul_ne_zero (Nat.cast_ne_zero.2 hN.ne') (T.algebraMapNeZero_11 k) h'

abbrev ConeCarrier (N : ℕ) (k : Fin T.r) : Type := localizationAwayMap (SubalgebraOpensCarrier g) (T.polynomialMvPolynomial_5 N k)

abbrev SubalgebraConeCarrierCarrier (N : ℕ) (k : Fin T.r) : Type := subalgebraInProof_31 (T.ConeCarrier N k) (SubalgebraOpensCarrier g)

theorem isLocalizationAway_2 {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    IsLocalization.Away (T.polynomialMvPolynomial_5 N k) (T.ConeCarrier N k) :=
  isLocalizationAway T.injectiveAlgebraMap_2 (T.valueNeZero_68 hN k)

def coneInProof_38 {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    T.cone.LocalizationAwayCarrier (C (N : ℤ) * T.ch k) ≃ₐ[T.cone.subalgebraInProof_17] T.ConeCarrier N k :=
  haveI : IsLocalization.Away (T.cone.zMod_22 (C (N : ℤ) * T.ch k)) (T.ConeCarrier N k) :=
    T.isLocalizationAway_2 hN k
  IsLocalization.algEquiv (Submonoid.powers (T.cone.zMod_22 (C (N : ℤ) * T.ch k))) _ _

theorem algebraMapIdentity_192 (N : ℕ) (k : Fin T.r) (x : T.cone.subalgebraInProof_17) :
    algebraMap (T.ConeCarrier N k) (SubalgebraOpensCarrier g) (algebraMap T.cone.subalgebraInProof_17 (T.ConeCarrier N k) x) =
      algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) x := rfl

theorem injectiveAlgebraMap_22 (N : ℕ) (k : Fin T.r) :
    Function.Injective (algebraMap (T.ConeCarrier N k) (SubalgebraOpensCarrier g)) := Subtype.val_injective

theorem isUnitAlgebraMap_3 {N : ℕ} (hN : 0 < N) (k : Fin T.r) :
    IsUnit (algebraMap T.cone.subalgebraInProof_17 (T.ConeCarrier N k) (T.cone.zMod_22 (T.ch k))) := by
  have : IsLocalization.Away (T.cone.zMod_22 (C (N : ℤ) * T.ch k)) (T.ConeCarrier N k) :=
    T.isLocalizationAway_2 hN k
  have h := IsLocalization.Away.algebraMap_isUnit (S := T.ConeCarrier N k) (T.cone.zMod_22 (C (N : ℤ) * T.ch k))
  rw [show T.cone.zMod_22 (C (N : ℤ) * T.ch k) = T.cone.zMod_22 (C (N : ℤ)) * T.cone.zMod_22 (T.ch k)
    from map_mul _ _ _, map_mul] at h
  exact isUnit_of_mul_isUnit_right h

theorem algebraMapMemRange_2 {N : ℕ} (k : Fin T.r) (b : T.ConeCarrier N k) :
    algebraMap (T.ConeCarrier N k) (SubalgebraOpensCarrier g) b ∈ (fractionRingSubalgebraOpens g).range := by
  obtain ⟨x, hx⟩ := b
  change x ∈ (fractionRingSubalgebraOpens g).range
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨(T.ρ (C (N : ℤ) * T.ch k))⁻¹, map_inv₀ _ _⟩
  | algebraMap r =>
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨T.ρ G, rfl⟩
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem minorEqAlgebraMap {N : ℕ} (hN : 0 < N) (h : 2 * T.N₀ ∣ N) (k : Fin T.r) :
    ∃ B : InjectiveInjectiveAlgebraMapMinor g M T.c (T.ConeCarrier N k),
      (∀ E, B.minor E = algebraMap _ _ (T.cone.zMod_22 (T.D E))) ∧
      ∀ a, B.null a = algebraMap _ _ (T.cone.zMod_22 (X (.inl (T.hConeEquiv.symm a)))) := by
  have hN₀ : T.N₀ ∣ N := (dvd_mul_left T.N₀ 2).trans h
  obtain ⟨m, hm⟩ := (dvd_mul_right 2 T.N₀).trans h
  have := T.isLocalizationAway_2 hN k
  let null : CharZeroDerivationRankGermData g M → T.ConeCarrier N k :=
    fun a => algebraMap _ _ (T.cone.zMod_22 (X (.inl (T.hConeEquiv.symm a))))
  have mvPolynomialInProof_1019 : ∀ a, algebraMap (T.ConeCarrier N k) (SubalgebraOpensCarrier g) (null a) = subalgebraOpens_7 g (expInProof_5 M a) := by
    intro a
    rw [algebraMapIdentity_192, algebraMapIdentity_151, T.hInlEqAlgebraMap, Equiv.apply_symm_apply, algebraMapIdentity_482]
  refine ⟨{
    injective := T.injectiveAlgebraMap_22 N k
    mem_range := T.algebraMapMemRange_2 k
    isUnitInProof_5 := ?_
    root := algebraMap _ _ (T.cone.zMod_22 T.root)
    hAlgebraMapIdentity_3 := ?_
    null := null
    hAlgebraMapEqSubalgebraOpens := mvPolynomialInProof_1019
    minor := fun E => algebraMap _ _ (T.cone.zMod_22 (T.D E))
    hAlgebraMapEqVolume := ?_
    hIdealEqTop := idealEqTop_12 (T.coneInProof_38 hN k) _ (T.submoduleEqTop_4 N hN₀ k)
    hIdealEqTop_2 := ?_ }, fun E => rfl, fun a => rfl⟩
  · have hu := IsLocalization.Away.algebraMap_isUnit (S := T.ConeCarrier N k) (T.polynomialMvPolynomial_5 N k)
    have h2 : T.polynomialMvPolynomial_5 N k = 2 * T.cone.zMod_22 (C (m : ℤ) * T.ch k) := by
      rw [polynomialMvPolynomial_5, hm, ← map_ofNat (Ideal.Quotient.mk T.cone.I) 2, ← map_mul]
      congr 1
      rw [← mul_assoc, ← map_ofNat (C : ℤ →+* MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) 2, ← map_mul]
      push_cast
      rfl
    have h3 := congrArg (algebraMap T.cone.subalgebraInProof_17 (T.ConeCarrier N k)) h2
    rw [map_mul, map_ofNat] at h3
    rw [h3] at hu
    exact isUnit_of_mul_isUnit_left hu
  · rw [algebraMapIdentity_192, algebraMapIdentity_151, T.hRootEqAlgebraMap, algebraMapIdentity_215]
  · intro E
    rw [algebraMapIdentity_192, algebraMapIdentity_151, T.hAlgebraMapIdentity, map_mul, map_natCast, algebraMapIdentity_482]
  · intro s
    obtain ⟨n, hn, hρ⟩ := T.integerInProof_7 k
    have hch : algebraMap T.cone.subalgebraInProof_17 (T.ConeCarrier N k) (T.cone.zMod_22 (T.ch k)) =
        ∑ σ, (n σ : T.ConeCarrier N k) * ∏ t, null (σ t) := by
      apply T.injectiveAlgebraMap_22 N k
      rw [algebraMapIdentity_192, algebraMapIdentity_151, hρ, map_sum, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, map_mul, map_intCast, map_intCast, map_prod, algebraMapIdentity_482, expInProof_16]
      simp only [mvPolynomialInProof_1019, SubmonoidClass.coe_finsetProd, map_prod]
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (T.isUnitAlgebraMap_3 hN k)
    rw [hch]
    refine Ideal.sum_mem _ fun σ _ => ?_
    by_cases hσ : n σ = 0
    · simp [hσ]
    have hparImpl := hn σ hσ
    let t : CharZeroDerivationRankGermData g 2 :=
      (fun j => ⟨(s.1 j : ℕ) % 2, Nat.mod_lt _ two_pos⟩, fun j => ⟨(s.2 j : ℕ) % 2, Nat.mod_lt _ two_pos⟩)
    have hst : ArithmeticAbelianHeightsCondition_16 (σ t) s := fun j => ⟨(hparImpl t j).1, (hparImpl t j).2⟩
    refine Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ t)) ?_)
    exact Ideal.subset_span ⟨σ t, hst, rfl⟩

theorem injectiveSubtype {N : ℕ} (hN : 0 < N) (h : 2 * T.N₀ ∣ N) (k : Fin T.r) :
    Nonempty (InjectiveInjectiveAlgebraMapMinor g M T.c (T.SubalgebraConeCarrierCarrier N k)) :=
  ⟨(T.minorEqAlgebraMap hN h k).choose.injectiveSubtype_3⟩

theorem subalgebraOpensIff {N : ℕ} (hN : 0 < N) (k : Fin T.r) {x : SubalgebraOpensCarrier g} :
    x ∈ subalgebraInProof_31 (T.ConeCarrier N k) (SubalgebraOpensCarrier g) ↔ ∃ (m : ℕ) (F : subalgebraOpens g), F ∈ subalgebraSubalgebraOpens g M ∧
      x * fractionRingSubalgebraOpens g (T.ρ (T.ch k)) ^ m = subalgebraOpens_7 g F := by
  have := T.isLocalizationAway_2 hN k
  have hch := T.algebraMapNeZero_11 k
  have hN' : (N : SubalgebraOpensCarrier g) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  change _ ↔ ∃ (m : ℕ) (F : subalgebraOpens g), F ∈ subalgebraSubalgebraOpens g M ∧
    x * algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.ch k)) ^ m = subalgebraOpens_7 g F
  constructor
  · intro hx
    obtain ⟨n, b, hn, hb⟩ := (subalgebraIffAlgebraMap _ _).1 hx
    obtain ⟨j, r, hr⟩ := IsLocalization.Away.surj (T.polynomialMvPolynomial_5 N k) b
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hr' := congrArg (algebraMap (T.ConeCarrier N k) (SubalgebraOpensCarrier g)) hr
    rw [map_mul, map_pow, algebraMapIdentity_192, algebraMapIdentity_192, algebraMapIdentity_110] at hr'
    obtain ⟨m', F, hF, errInProof_15⟩ := T.powMemI G k
    have hConeIdentity_17 := congrArg (coneInProof_33 g) errInProof_15
    rw [map_mul, map_pow, algebraMapIdentity_482, algebraMapIdentity_528, algebraMapIdentity_528] at hConeIdentity_17
    have hn' : (n : SubalgebraOpensCarrier g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine ⟨j + m', ((n : ℚ) * N ^ j)⁻¹ • F, Subalgebra.smul_mem _ hF _, ?_⟩
    rw [map_rat_smul, Rat.smul_def]
    push_cast
    field_simp
    linear_combination (↑N * algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.ch k))) ^ j *
      algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.ch k)) ^ m' * hb +
      algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.ch k)) ^ m' * hr' + hConeIdentity_17
  · rintro ⟨m, F, hF, hx⟩
    obtain ⟨n, G, hn, hG⟩ := T.mvPolynomialCone F hF
    have hG' : algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 G) = n * subalgebraOpens_7 g F := by
      rw [algebraMapIdentity_151, hG, map_mul, map_natCast, algebraMapIdentity_482]
    have hn' : (n : SubalgebraOpensCarrier g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    let fderivIdentity_6 : T.ConeCarrier N k :=
      ⟨(algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.polynomialMvPolynomial_5 N k))⁻¹, Algebra.subset_adjoin rfl⟩
    have hmem : (n : SubalgebraOpensCarrier g)⁻¹ * algebraMap (T.ConeCarrier N k) (SubalgebraOpensCarrier g)
        (algebraMap _ _ (T.cone.zMod_22 G) * ((N : T.ConeCarrier N k) * fderivIdentity_6) ^ m) ∈
          subalgebraInProof_31 (T.ConeCarrier N k) (SubalgebraOpensCarrier g) :=
      mul_mem (Algebra.subset_adjoin ⟨n, rfl⟩) (Subalgebra.algebraMap_mem _ _)
    convert hmem using 1
    have hd : algebraMap (T.ConeCarrier N k) (SubalgebraOpensCarrier g) fderivIdentity_6 =
        ((N : SubalgebraOpensCarrier g) * algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.ch k)))⁻¹ := by
      change (algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.polynomialMvPolynomial_5 N k))⁻¹ = _
      rw [algebraMapIdentity_110]
    rw [map_mul, map_pow, map_mul, map_natCast, hd, algebraMapIdentity_192, hG']
    have hNa : (N : SubalgebraOpensCarrier g) * ((N : SubalgebraOpensCarrier g) *
        algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.ch k)))⁻¹ =
        (algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.ch k)))⁻¹ := by
      field_simp
    rw [hNa, ← hx, inv_pow]
    field_simp

theorem idealEqTop_8 {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) :
    Ideal.span (Set.range fun f => algebraMap _ (T.ConeCarrier N k) (T.cone.zMod_22 (T.cone.W f))) = ⊤ :=
  idealEqTop_12 (T.coneInProof_38 hN k) _ (T.existsMatrixElim N h k)

theorem formallySmoothInProof {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) :
    Algebra.FormallySmooth ℤ (T.ConeCarrier N k) :=
  haveI := T.smooth N h k
  Algebra.FormallySmooth.of_equiv ((T.coneInProof_38 hN k).restrictScalars ℤ)

theorem algebraMapGt_9 {N : ℕ} (hN : 0 < N) (h : T.N₀ ∣ N) (k : Fin T.r) {f : T.cone.Φ}
    (hf : T.cone.W f ∉ T.cone.I) : Nonempty (PDerivationLifts.PartDerivationExpandOnFunData ℤ
      (fun s => algebraMap _ (T.ConeCarrier N k) (T.cone.zMod_22 (X (.inl (T.hConeEquiv.symm (T.hConeEquivFrame f s))))))
      (algebraMap _ (T.ConeCarrier N k) (T.cone.zMod_22 (T.cone.W f)))) :=
  ⟨letIToRingHom_2 ((T.coneInProof_38 hN k).restrictScalars ℤ) (T.partDerivative N h k f hf)
    (fun _ => (T.coneInProof_38 hN k).commutes _) ((T.coneInProof_38 hN k).commutes _)⟩

theorem algebraMapIdentity_90 {σ : SubalgebraOpensCarrier g →+* SubalgebraOpensCarrier g}
    (hσ : ∀ (d : ℕ) (F : subalgebraOpens g), MatrixOpensCondition d F → σ (subalgebraOpens_7 g F) = 2 ^ d * subalgebraOpens_7 g F)
    {d : ℕ} {G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ} (hG : G.IsWeightedHomogeneous T.cone.expBound d) :
    σ (algebraMap _ (SubalgebraOpensCarrier g) (T.cone.zMod_22 G)) = 2 ^ d * algebraMap _ (SubalgebraOpensCarrier g) (T.cone.zMod_22 G) := by
  obtain ⟨e, P, Q, hQ, hP, hQf, hPQ⟩ := T.mvPolynomialCone_2 G d hG
  have h1 := congrArg (coneInProof_33 g) hPQ
  rw [map_mul, algebraMapIdentity_482, algebraMapIdentity_482] at h1
  have hQ' : subalgebraOpens_7 g Q ≠ 0 := fun h0 => hQ (injectiveSubalgebraOpens (h0.trans (map_zero _).symm))
  have h2 := congrArg σ h1
  rw [map_mul, hσ _ _ hQf, hσ _ _ hP] at h2
  rw [algebraMapIdentity_151]
  have h3 : (σ (coneInProof_33 g (T.ρ G)) - 2 ^ d * coneInProof_33 g (T.ρ G)) * (2 ^ e * subalgebraOpens_7 g Q) = 0 := by
    rw [pow_add] at h2
    linear_combination h2 - 2 ^ d * 2 ^ e * h1
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact sub_eq_zero.1 h4
  · exact absurd h4 (mul_ne_zero (pow_ne_zero _ two_ne_zero) hQ')

theorem isWeightedHomogeneousEqR {σ : SubalgebraOpensCarrier g →+* SubalgebraOpensCarrier g}
    (hσ : ∀ (d : ℕ) (F : subalgebraOpens g), MatrixOpensCondition d F → σ (subalgebraOpens_7 g F) = 2 ^ d * subalgebraOpens_7 g F)
    {d : ℕ} {r : T.cone.subalgebraInProof_17}
    (hr : σ (algebraMap _ (SubalgebraOpensCarrier g) r) = 2 ^ d * algebraMap _ (SubalgebraOpensCarrier g) r) :
    ∃ G : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, G.IsWeightedHomogeneous T.cone.expBound d ∧ T.cone.zMod_22 G = r := by
  obtain ⟨G₀, rfl⟩ := Ideal.Quotient.mk_surjective r
  set D := max (weightedTotalDegree T.cone.expBound G₀) d
  have hsum : G₀ = ∑ m ∈ Finset.range (D + 1), weightedHomogeneousComponent T.cone.expBound m G₀ := by
    conv_lhs => rw [← sum_weightedHomogeneousComponent T.cone.expBound G₀]
    refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h'
    exact hm (weightedHomogeneousComponent_eq_zero _ _ (by omega))
  refine ⟨weightedHomogeneousComponent T.cone.expBound d G₀,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, T.injectiveAlgebraMap_2 ?_⟩
  let y : ℕ → SubalgebraOpensCarrier g := fun m =>
    algebraMap _ _ (T.cone.zMod_22 (weightedHomogeneousComponent T.cone.expBound m G₀))
  have hy : ∀ m, σ (y m) = 2 ^ m * y m := fun m =>
    T.algebraMapIdentity_90 hσ (weightedHomogeneousComponent_isWeightedHomogeneous _ _)
  have hx : algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (Ideal.Quotient.mk T.cone.I G₀) =
      ∑ m ∈ Finset.range (D + 1), y m := by
    conv_lhs => rw [hsum]
    simp only [y, map_sum]
  have hdSImpl : d ∈ Finset.range (D + 1) := Finset.mem_range.2 (by omega)
  have h0 := valueEqZero_1233 σ (Finset.range (D + 1))
    (fun m => y m - if m = d then algebraMap _ _ (Ideal.Quotient.mk T.cone.I G₀) else 0)
    (fun m _ => by
      split_ifs with hmdImpl
      · subst hmdImpl
        rw [map_sub, hy, hr]
        ring
      · simpa using hy m)
    (by simp [Finset.sum_sub_distrib, hdSImpl, ← hx])
    d hdSImpl
  simpa [sub_eq_zero] using h0

end ConeConeFrameData

end Arithmetic.AbelianHeights
