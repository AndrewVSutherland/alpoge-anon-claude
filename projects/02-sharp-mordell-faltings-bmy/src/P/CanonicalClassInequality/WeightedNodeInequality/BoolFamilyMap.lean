import P.CanonicalClassInequality.NodeLengthInequality.Uniform
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves Parshin.NodalReduction
open scoped NNReal Classical Matrix

namespace DistConditionImageCondition

section Value

variable {F : Type} [Field F] (σ : F ≃+* F) (V : ValuationSubring F)

def valueGroupInProof_3 (γ : (V.comap (σ : F →+* F)).ValueGroup) : V.ValueGroup :=
  V.valuation (σ (Function.surjInv (V.comap (σ : F →+* F)).valuation_surjective γ))

theorem valueGroupEqValuation_3 (f : F) : valueGroupInProof_3 σ V ((V.comap (σ : F →+* F)).valuation f) = V.valuation (σ f) :=
  (comapIffValuation_16 V (σ : F →+* F) _ _).1 (Function.surjInv_eq _ _)

theorem valueGroupIff_4 (a b : (V.comap (σ : F →+* F)).ValueGroup) : valueGroupInProof_3 σ V a ≤ valueGroupInProof_3 σ V b ↔ a ≤ b := by
  obtain ⟨f, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective a
  obtain ⟨g, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective b
  rw [valueGroupEqValuation_3, valueGroupEqValuation_3]
  exact (comapIffValuation_18 V (σ : F →+* F) f g).symm

theorem monotoneValueGroup : Monotone (valueGroupInProof_3 σ V) := fun _ _ h => (valueGroupIff_4 σ V _ _).2 h

theorem valueGroupIff_3 {a b : (V.comap (σ : F →+* F)).ValueGroup} : valueGroupInProof_3 σ V a = valueGroupInProof_3 σ V b ↔ a = b := by
  simp only [le_antisymm_iff, valueGroupIff_4]

theorem valueGroupIdentity_3 (a b : (V.comap (σ : F →+* F)).ValueGroup) : valueGroupInProof_3 σ V (a * b) = valueGroupInProof_3 σ V a * valueGroupInProof_3 σ V b := by
  obtain ⟨f, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective a
  obtain ⟨g, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective b
  rw [← map_mul, valueGroupEqValuation_3, valueGroupEqValuation_3, valueGroupEqValuation_3, map_mul, map_mul]

theorem valueGroupEqZero : valueGroupInProof_3 σ V 0 = 0 := by
  rw [← (V.comap (σ : F →+* F)).valuation.map_zero, valueGroupEqValuation_3, map_zero, map_zero]

theorem valueGroupEqOne_3 : valueGroupInProof_3 σ V 1 = 1 := by
  rw [← (V.comap (σ : F →+* F)).valuation.map_one, valueGroupEqValuation_3, map_one, map_one]

theorem valueGroupIdentity_4 (a : (V.comap (σ : F →+* F)).ValueGroup) (n : ℕ) : valueGroupInProof_3 σ V (a ^ n) = valueGroupInProof_3 σ V a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, valueGroupEqOne_3]
  | succ n ih => rw [pow_succ, valueGroupIdentity_3, ih, pow_succ]

theorem valueGroupEqMax_5 (a b : (V.comap (σ : F →+* F)).ValueGroup) :
    valueGroupInProof_3 σ V (max a b) = max (valueGroupInProof_3 σ V a) (valueGroupInProof_3 σ V b) :=
  (monotoneValueGroup σ V).map_max

theorem valueGroupEqSup {ι : Type} (s : Finset ι) (g : ι → (V.comap (σ : F →+* F)).ValueGroup) :
    valueGroupInProof_3 σ V (s.sup g) = s.sup fun i => valueGroupInProof_3 σ V (g i) :=
  Finset.apply_sup_eq_sup_comp _ (valueGroupEqMax_5 σ V) (by simp only [bot_eq_zero, valueGroupEqZero])

end Value

section Span

theorem submoduleInclusion_7 {R R' M M' : Type} [Semiring R] [Semiring R'] [AddCommMonoid M] [AddCommMonoid M']
    [Module R M] [Module R' M'] (f : R → R') (T : M →+ M') (hT : ∀ (c : R) m, T (c • m) = f c • T m)
    (A : Set M) : T '' (Submodule.span R A : Set M) ⊆ Submodule.span R' (T '' A) := by
  rintro _ ⟨m, hm, rfl⟩
  induction hm using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [hT]; exact Submodule.smul_mem _ _ hx

theorem submoduleIdentity_216 {R R' M M' : Type} [Semiring R] [Semiring R'] [AddCommMonoid M] [AddCommMonoid M']
    [Module R M] [Module R' M'] (f : R → R') (T : M →+ M') (hT : ∀ (c : R) m, T (c • m) = f c • T m)
    {A B : Set M} (h : Submodule.span R A = Submodule.span R B) :
    Submodule.span R' (T '' A) = Submodule.span R' (T '' B) := by
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨a, ha, rfl⟩
    exact submoduleInclusion_7 f T hT B ⟨a, h ▸ Submodule.subset_span ha, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact submoduleInclusion_7 f T hT A ⟨a, h.symm ▸ Submodule.subset_span ha, rfl⟩

end Span

section Maps

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (j : CommAlgebraMapNeTopData Ω F F)

def toFunMapZero_4 (ρ : ℕ) : submoduleAddSubmonoid F ρ →+ submoduleAddSubmonoid F ρ where
  toFun g := (j.σ ∘ g.1, j.σ g.2)
  map_zero' := by ext <;> simp
  map_add' g g' := by ext <;> simp

def boolFamilyMap : F × F →+ F × F where
  toFun g := (j.σ g.1, j.σ g.2)
  map_zero' := by ext <;> simp
  map_add' g g' := by ext <;> simp

def toFunMapZero_6 (τ : Ω ≃+* Ω) (ρ : ℕ) : (Fin ρ → Ω) →+ (Fin ρ → Ω) where
  toFun v := τ ∘ v
  map_zero' := by ext; simp
  map_add' v v' := by ext; simp

def valuationSubringMemComap_3 (V : ValuationSubring F) (c : V.comap (j.σ : F →+* F)) : V := ⟨j.σ c, ValuationSubring.mem_comap.1 c.2⟩

theorem smulDefEq {ρ : ℕ} (V : ValuationSubring F) (c : V.comap (j.σ : F →+* F)) (g : submoduleAddSubmonoid F ρ) :
    toFunMapZero_4 j ρ (c • g) = valuationSubringMemComap_3 j V c • toFunMapZero_4 j ρ g := by
  ext i <;> simp [toFunMapZero_4, valuationSubringMemComap_3, Algebra.smul_def]

theorem boolFamilyMapIdentity (V : ValuationSubring F) (c : V.comap (j.σ : F →+* F)) (g : F × F) :
    boolFamilyMap j (c • g) = valuationSubringMemComap_3 j V c • boolFamilyMap j g := by
  ext <;> simp [boolFamilyMap, valuationSubringMemComap_3, Algebra.smul_def]

def integerInProof_14 (τ : Ω ≃+* Ω) {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (τ a)) (c : b'.integer) : b.integer :=
  ⟨τ c, by rw [Valuation.mem_integer_iff, ← h]; exact c.2⟩

theorem integerIdentity_2 (τ : Ω ≃+* Ω) {ρ : ℕ} {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (τ a)) (c : b'.integer)
    (v : Fin ρ → Ω) : toFunMapZero_6 τ ρ (c • v) = integerInProof_14 τ h c • toFunMapZero_6 τ ρ v := by
  ext i; simp [toFunMapZero_6, integerInProof_14, Subring.smul_def]

theorem submoduleIff_75 (τ : Ω ≃+* Ω) {ρ : ℕ} {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (τ a))
    (A : Set (Fin ρ → Ω)) (w : Fin ρ → Ω) :
    τ ∘ w ∈ Submodule.span b.integer ((τ ∘ ·) '' A) ↔ w ∈ Submodule.span b'.integer A := by
  constructor
  · intro hw
    have h' : ∀ a, b a = b' (τ.symm a) := fun a => by rw [h, τ.apply_symm_apply]
    have := submoduleInclusion_7 (integerInProof_14 τ.symm h') (toFunMapZero_6 τ.symm ρ) (integerIdentity_2 τ.symm h') _ ⟨τ ∘ w, hw, rfl⟩
    have e : ∀ v : Fin ρ → Ω, τ.symm ∘ (τ ∘ v) = v := fun v => by ext; simp
    simpa [toFunMapZero_6, Set.image_image, e] using this
  · intro hw
    exact submoduleInclusion_7 (integerInProof_14 τ h) (toFunMapZero_6 τ ρ) (integerIdentity_2 τ h) A ⟨w, hw, rfl⟩

end Maps

section valuationSurjective

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}
  {E : Ext Ω F ρ r} {j : CommAlgebraMapNeTopData Ω F F}

theorem imageInProof_8 (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) :
    (mvPolynomialSubring (d.image (ExplicitConstantsFormCarrier.valuationStrictBound j)) : Set (Fin ρ → Ω)) = (j.τ ∘ ·) '' (mvPolynomialSubring d : Set (Fin ρ → Ω)) := by
  simp only [mvPolynomialSubring, Finset.coe_image, Set.image_image]; rfl

theorem imageIdentity_8 (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) :
    (valuationLtIsAlgebraic (d.image (ExplicitConstantsFormCarrier.valuationStrictBound j)) : Set (submoduleAddSubmonoid F ρ)) = toFunMapZero_4 j ρ '' (valuationLtIsAlgebraic d : Set (submoduleAddSubmonoid F ρ)) := by
  simp only [valuationLtIsAlgebraic, Finset.coe_image, Set.image_image]; rfl

theorem tailGtIff_3 {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a)) (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) (v : Fin ρ → Ω) :
    j.τ ∘ v ∈ tailGt b (d.image (ExplicitConstantsFormCarrier.valuationStrictBound j)) ↔ v ∈ tailGt b' d := by
  have e : ∀ i : ExplicitConstantsFormCarrier Ω F ρ, (ExplicitConstantsFormCarrier.valuationStrictBound j i).c • (j.τ ∘ v) = j.τ ∘ (i.c • v) := fun i => by
    ext; simp [ExplicitConstantsFormCarrier.valuationStrictBound]
  simp only [tailGt, Set.mem_ofPred_eq, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, e, imageInProof_8, submoduleIff_75 j.τ h]

theorem tailGtIdentity {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a)) (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) :
    tailGt b (d.image (ExplicitConstantsFormCarrier.valuationStrictBound j)) = (j.τ ∘ ·) '' tailGt b' d := by
  ext v
  constructor
  · intro hvImpl
    have e : j.τ ∘ (j.τ.symm ∘ v) = v := by ext; simp
    refine ⟨j.τ.symm ∘ v, (tailGtIff_3 h d _).1 (by rw [e]; exact hvImpl), e⟩
  · rintro ⟨v, hvImpl, rfl⟩
    exact (tailGtIff_3 h d v).2 hvImpl

theorem dotProductMapSumEq (τ : Ω ≃+* Ω) {ι : Type} [Fintype ι] (κ v : ι → Ω) (hκ : ∀ i, τ (κ i) = κ i) :
    κ ⬝ᵥ (τ ∘ v) = τ (κ ⬝ᵥ v) := by
  simp [dotProduct, map_sum, map_mul, hκ]

theorem matrixMulVecEq_4 (τ : Ω ≃+* Ω) (Ξ : Matrix (Fin r) (Fin ρ) Ω) (powerSeriesCoeff_13 : ∀ a i, τ (Ξ a i) = Ξ a i)
    (w : Fin ρ → Ω) (a : Fin r) : (Ξ *ᵥ (τ ∘ w)) a = τ ((Ξ *ᵥ w) a) := by
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul, powerSeriesCoeff_13]

variable (j) in
theorem injectiveIdentityEqValueGroup (V : ValuationSubring F) (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) :
    injectiveIdentity (d.image (ExplicitConstantsFormCarrier.valuationStrictBound j)) V = valueGroupInProof_3 j.σ V (injectiveIdentity d (V.comap (j.σ : F →+* F))) := by
  rw [injectiveIdentity, injectiveIdentity, valueGroupEqSup, Finset.sup_image]
  exact Finset.sup_congr rfl fun i _ => (valueGroupEqValuation_3 _ _ _).symm

variable (j) in
theorem colIdentity_2 (V : ValuationSubring F) (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) :
    mvPolynomialPolynomial_3 (d.image (ExplicitConstantsFormCarrier.valuationStrictBound j)) V = valueGroupInProof_3 j.σ V (mvPolynomialPolynomial_3 d (V.comap (j.σ : F →+* F))) := by
  rw [mvPolynomialPolynomial_3, mvPolynomialPolynomial_3, valueGroupEqSup, Finset.sup_image]
  exact Finset.sup_congr rfl fun i _ => (valueGroupEqValuation_3 _ _ _).symm

theorem tailIdentity (hj : E.DistCondition L t j) (V : ValuationSubring F) :
    mapDomainEqDegree t E V = valueGroupInProof_3 j.σ V (mapDomainEqDegree t E (V.comap (j.σ : F →+* F))) := by
  rw [mapDomainEqDegree, mapDomainEqDegree, valueGroupIdentity_4, valueGroupEqMax_5, valueGroupEqOne_3, valueGroupEqValuation_3, j.comm, hj.base]

theorem supEqValueGroup (hj : E.DistCondition L t j) (V : ValuationSubring F) :
    E.l.sup V.valuation = valueGroupInProof_3 j.σ V (E.l.sup (V.comap (j.σ : F →+* F)).valuation) := by
  rw [valueGroupEqSup]
  exact Finset.sup_congr rfl fun q hq => by rw [valueGroupEqValuation_3, hj.l q hq]

theorem subgroupEquivIdentity_2 (hj : E.DistCondition L t j) (V : ValuationSubring F) (i : Fin ρ) :
    E.prodMemF V i = j.σ (E.prodMemF (V.comap (j.σ : F →+* F)) i) := by
  simp only [Ext.prodMemF, ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, hj.x]
  split_ifs <;> simp [hj.h]

theorem comapInProof_4 {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a)) {V : ValuationSubring F}
    (hV : ValuationConditionConjCondition b V) : ValuationConditionConjCondition b' (V.comap (j.σ : F →+* F)) := fun a ha => by
  rw [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, j.comm]
  exact hV _ (h a ▸ ha)

end valuationSurjective

section PhaseMapZeroEvenPhaseData

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}
  {E : Ext Ω F ρ r} {j : CommAlgebraMapNeTopData Ω F F}

theorem commEq {ρ : ℕ} (a : F) (e : Fin ρ → Ω) : toFunMapZero_4 j ρ (a • up F e) = j.σ a • up F (j.τ ∘ e) := by
  ext i <;> simp [toFunMapZero_4, up, j.comm]

theorem imageInProof_2 (hj : E.DistCondition L t j) {n : ℕ} {d : Finset (ExplicitConstantsFormCarrier Ω F ρ)} (h : IntegralIdentityLogCondition E n d) :
    IntegralIdentityLogCondition E n (d.image (ExplicitConstantsFormCarrier.valuationStrictBound j)) := by
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · obtain ⟨i, hi, hc⟩ := h.base.1
    exact ⟨_, Finset.mem_image_of_mem _ hi, by simpa [ExplicitConstantsFormCarrier.valuationStrictBound] using hc⟩
  · rw [imageInProof_8, eq_top_iff]
    intro v _
    have hT : ∀ (c : Ω) (m : Fin ρ → Ω), toFunMapZero_6 j.τ ρ (c • m) = j.τ c • toFunMapZero_6 j.τ ρ m := fun c m => by
      ext; simp [toFunMapZero_6]
    have e : toFunMapZero_6 j.τ ρ (j.τ.symm ∘ v) = v := by ext; simp [toFunMapZero_6]
    exact submoduleInclusion_7 (fun c : Ω => j.τ c) (toFunMapZero_6 j.τ ρ) hT (mvPolynomialSubring d : Set (Fin ρ → Ω))
      ⟨j.τ.symm ∘ v, by rw [h.base.2]; trivial, e⟩
  · have hV' : ∀ a, algebraMap Ω F a ∈ V.comap (j.σ : F →+* F) := fun a => by
      rw [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, j.comm]
      exact hV _
    obtain ⟨h1, h2, h3⟩ := h.sec _ hV'
    refine ⟨?_, ?_, ?_⟩
    · rw [injectiveIdentityEqValueGroup, supEqValueGroup hj, ← valueGroupIdentity_4, ← valueGroupIdentity_4, h1]
    · rw [colIdentity_2, supEqValueGroup hj, ← valueGroupIdentity_4, ← valueGroupIdentity_4, h2]
    · intro i hi k
      obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hi
      have := (valueGroupIff_4 j.σ V _ _).2 (h3 i₀ hi₀ k)
      rw [valueGroupEqValuation_3, ← injectiveIdentityEqValueGroup] at this
      simpa [ExplicitConstantsFormCarrier.valuationStrictBound, subgroupEquivIdentity_2 hj V k, map_sub, map_mul] using this

theorem imageInProof_20 (hj : E.DistCondition L t j) {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a))
    {d : Finset (ExplicitConstantsFormCarrier Ω F ρ)} {V : ValuationSubring F} (hF : AtTopMeasureCondition t E b' d (V.comap (j.σ : F →+* F))) :
    AtTopMeasureCondition t E b (d.image (ExplicitConstantsFormCarrier.valuationStrictBound j)) V := by
  obtain ⟨u, x, s, hu, hx, hs, hvu, hxV, ⟨p, hp, ⟨c, p₀, hp₀, rfl⟩, w, hspImpl⟩, heq⟩ := hF
  refine ⟨j.σ u, j.σ x, j.σ s, by simpa using hu, by simpa using hx, by simpa using hs, ?_,
    ValuationSubring.mem_comap.1 hxV, ⟨j.τ ∘ (c • p₀), (tailGtIff_3 h d _).2 hp,
      ⟨j.τ c, j.τ ∘ p₀, by rw [imageInProof_8]; exact ⟨p₀, hp₀, rfl⟩, by ext; simp⟩, j.σ ∘ w, ?_⟩, ?_⟩
  · rw [← valueGroupEqValuation_3, hvu, injectiveIdentityEqValueGroup]
  · rw [imageIdentity_8, submoduleIdentity_216 (valuationSubringMemComap_3 j V) (toFunMapZero_4 j ρ) (smulDefEq j V) hspImpl, Set.image_union, Set.image_insert_eq,
      Set.image_singleton, Set.image_image, tailGtIdentity h d, Set.image_image]
    simp only [commEq, map_div₀]
    rfl
  · have := congrArg (valueGroupInProof_3 j.σ V) heq
    rw [valueGroupIdentity_3, valueGroupIdentity_3, valueGroupIdentity_4, valueGroupIdentity_4, valueGroupEqValuation_3, valueGroupEqValuation_3, ← tailIdentity hj, ← supEqValueGroup hj, map_mul] at this
    exact this

theorem matrixZModEqBoolFamilyMap (hj : E.DistCondition L t j) (g : submoduleAddSubmonoid F ρ) : matrixZMod E.κ (toFunMapZero_4 j ρ g) = boolFamilyMap j (matrixZMod E.κ g) := by
  ext <;> simp [matrixZMod, toFunMapZero_4, boolFamilyMap, map_sum, Algebra.smul_def, j.comm, hj.κ]

theorem boolFamilyMapEqMatrixIdentity (hj : E.DistCondition L t j) (hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f)) (s f : F) :
    boolFamilyMap j (s • matrixIdentity_10 E.a E.X.D f) = j.σ s • matrixIdentity_10 E.a E.X.D (j.σ f) := by
  ext <;> simp [boolFamilyMap, matrixIdentity_10, hj.a, hD, map_div₀]

theorem imageInProof_17 (hj : E.DistCondition L t j) (hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f)) {d : Finset (ExplicitConstantsFormCarrier Ω F ρ)}
    {V : ValuationSubring F} (hL : MatrixZModSubmoduleCondition E d (V.comap (j.σ : F →+* F))) : MatrixZModSubmoduleCondition E (d.image (ExplicitConstantsFormCarrier.valuationStrictBound j)) V := by
  intro i hi
  obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hi
  have h1 := submoduleInclusion_7 (valuationSubringMemComap_3 j V) (boolFamilyMap j) (boolFamilyMapIdentity j V) _ ⟨_, hL i₀ hi₀, rfl⟩
  have e : (ExplicitConstantsFormCarrier.valuationStrictBound j i₀).g = toFunMapZero_4 j ρ i₀.g := rfl
  rw [e, matrixZModEqBoolFamilyMap hj]
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨ω, ⟨i', hi', i'', hi'', rfl⟩, rfl⟩
  exact ⟨_, Finset.mem_image_of_mem _ hi', _, Finset.mem_image_of_mem _ hi'', boolFamilyMapEqMatrixIdentity hj hD _ _⟩

theorem imageInProof_13 (hj : E.DistCondition L t j) (hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f)) {b b' : FieldPointAbsoluteValueStrictData L t}
    (hm : b.MatrixAlgCondition j.τ b') {n : ℕ} {d : Finset (ExplicitConstantsFormCarrier Ω F ρ)} (hF : SubfieldWittVectorCondition L t E n b'.1 d) :
    SubfieldWittVectorCondition L t E n b.1 (d.image (ExplicitConstantsFormCarrier.valuationStrictBound j)) := by
  have h : ∀ a, b'.1 a = b.1 (j.τ a) := hm
  refine ⟨imageInProof_2 hj hF.adm, fun V hV => imageInProof_20 hj h (hF.valuationBound_2 _ (comapInProof_4 h hV)),
    fun V hV => imageInProof_17 hj hD (hF.log _ (comapInProof_4 h hV)), ?_⟩
  obtain ⟨c, hc⟩ := hF.hTailGtLeOne
  refine ⟨c, ?_⟩
  rw [tailGtIdentity h]
  rintro _ ⟨v, hvImpl, rfl⟩
  have := hc v hvImpl
  rw [h, map_mul, map_sub, hj.base, hj.const, ← dotProductMapSumEq j.τ _ _ hj.κ] at this
  exact this

theorem imageInProof_10 (hj : E.DistCondition L t j) {b b' : FieldPointAbsoluteValueStrictData L t} (hm : b.MatrixAlgCondition j.τ b') {d : Finset (ExplicitConstantsFormCarrier Ω F ρ)}
    {z y : ℝ} (hP : MatrixTailGtCondition E b'.1 d z y) : MatrixTailGtCondition E b.1 (d.image (ExplicitConstantsFormCarrier.valuationStrictBound j)) z y := by
  have h : ∀ a, b'.1 a = b.1 (j.τ a) := hm
  obtain ⟨m, m', h1, h2, h3, h4⟩ := hP
  have hdetImpl : ∀ M : Matrix (Fin ρ) (Fin ρ) Ω, (M.map j.τ).det = j.τ M.det := fun M => by
    rw [RingEquiv.map_det]; rfl
  refine ⟨m.map j.τ, m'.map j.τ, ?_, fun k => ⟨(tailGtIff_3 h d _).2 (h2 k).1, fun a => ?_⟩, ?_, ?_⟩
  · rw [tailGtIdentity h]
    rintro _ ⟨v, hvImpl, rfl⟩
    have : Set.range (m.map j.τ) = (j.τ ∘ ·) '' Set.range m := by
      ext w
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨m k, ⟨k, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, rfl⟩
    rw [this, submoduleIff_75 j.τ h]
    exact h1 v hvImpl
  · have e : m'.map j.τ k = j.τ ∘ m' k := rfl
    rw [e, matrixMulVecEq_4 j.τ E.Ξ hj.Ξ, ← h]
    exact (h2 k).2 a
  · rw [hdetImpl]
    exact (map_ne_zero _).2 h3
  · rw [hdetImpl, hdetImpl, ← h, ← h]
    exact h4

end PhaseMapZeroEvenPhaseData

end DistConditionImageCondition

open DistConditionImageCondition in
theorem formInProof_8 : BoundedDegreeCondition_12 := by
  intro k L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ j hj b b' n d hm
  have hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f) := (k.form.redInProof_7 Ω F E.X j hj.x).1
  exact ⟨imageInProof_13 hj hD hm, fun z y hP => imageInProof_10 hj hm hP⟩

end Arithmetic.Parshin.CanonicalClassInequality
