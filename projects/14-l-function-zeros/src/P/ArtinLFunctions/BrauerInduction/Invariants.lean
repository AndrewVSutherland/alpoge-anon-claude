module

public import P.ArtinLFunctions.BrauerInduction.ArtinLSeriesCondition

@[expose] public section

namespace ArtinLSeries

open scoped Classical

open Module

namespace CoeProjCoeSingleTheory

theorem linearMapIdentity_35 {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (T : (ι → W) →ₗ[ℂ] ι → W) :
    LinearMap.trace ℂ (ι → W) T =
      ∑ i, LinearMap.trace ℂ W
        (LinearMap.proj i ∘ₗ T ∘ₗ LinearMap.single ℂ (fun _ : ι => W) i) := by
  have hT : T = ∑ i, LinearMap.single ℂ (fun _ : ι => W) i ∘ₗ (LinearMap.proj i ∘ₗ T) := by
    refine LinearMap.ext fun v => funext fun j => ?_
    simp [LinearMap.sum_apply, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hT]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]

theorem linearMapIdentity_53 {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (S : Submodule ℂ M) (T : M →ₗ[ℂ] M) (hT : ∀ x ∈ S, T x ∈ S)
    (P : M →ₗ[ℂ] M) (hP : ∀ x, P x ∈ S) (errInProof_14 : ∀ x ∈ S, P x = x) :
    LinearMap.trace ℂ S (T.restrict hT) = LinearMap.trace ℂ M (T ∘ₗ P) := by
  have h1 : T.restrict hT = P.codRestrict S hP ∘ₗ (T ∘ₗ S.subtype) := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    simp [errInProof_14 _ (hT x x.2)]
  rw [h1, LinearMap.trace_comp_comm']
  congr 1

theorem sumIdentity_585 {G : Type*} [Group G] (H : Subgroup G) [Fintype H] (a : G)
    (F : H → ℂ) :
    (∑ h : H, if (h : G) = a then F h else 0) = if ha : a ∈ H then F ⟨a, ha⟩ else 0 := by
  split_ifs with ha
  · rw [Fintype.sum_eq_single ⟨a, ha⟩]
    · simp
    · intro h hNeInProof
      rw [if_neg]
      exact fun e => hNeInProof (Subtype.ext e)
  · refine Finset.sum_eq_zero fun h _ => ?_
    rw [if_neg]
    rintro rfl
    exact ha h.2

theorem mulIff_50 {G : Type*} [Group G] (h y g : G) :
    h⁻¹ * (y⁻¹ * g) = y⁻¹ ↔ h = y⁻¹ * g * y := by
  constructor
  · intro e
    calc h = h * y⁻¹ * y := by group
      _ = h * (h⁻¹ * (y⁻¹ * g)) * y := by rw [e]
      _ = y⁻¹ * g * y := by group
  · rintro rfl
    group

variable {G : Type*} [Group G] [Fintype G] (H : Subgroup G) {W : Type*} [AddCommGroup W]
  [Module ℂ W] (τ : Representation ℂ H W)

def submoduleInProof_540 : Submodule ℂ (G → W) where
  carrier := {f | ∀ (h : H) (x : G), f (h * x) = τ h (f x)}
  add_mem' := by
    intro f g hf hg h x
    simp [hf h x, hg h x]
  zero_mem' := by
    intro h x
    simp
  smul_mem' := by
    intro c f hf h x
    simp [hf h x]

def toFunMapAdd_31 (g : G) : (G → W) →ₗ[ℂ] G → W where
  toFun f x := f (x * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def affineHeightLeAdd : (G → W) →ₗ[ℂ] G → W where
  toFun f x := (Nat.card H : ℂ)⁻¹ • ∑ h : H, τ h⁻¹ (f (h * x))
  map_add' f g := by
    funext x
    simp [Finset.sum_add_distrib, smul_add]
  map_smul' c f := by
    funext x
    simp [Finset.smul_sum, smul_comm c]

theorem submoduleIffMul_8 {f : G → W} :
    f ∈ submoduleInProof_540 H τ ↔ ∀ (h : H) (x : G), f (h * x) = τ h (f x) := Iff.rfl

theorem submoduleMembership_140 (f : G → W) : affineHeightLeAdd H τ f ∈ submoduleInProof_540 H τ := by
  refine (submoduleIffMul_8 H τ).2 fun k x => ?_
  simp only [affineHeightLeAdd, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight k⁻¹)]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [mul_assoc, map_mul]

theorem fIdentity_62 {f : G → W} (hf : f ∈ submoduleInProof_540 H τ) : affineHeightLeAdd H τ f = f := by
  funext x
  have hτ : ∀ h : H, τ h⁻¹ (f (h * x)) = f x := fun h => by
    rw [(submoduleIffMul_8 H τ).1 hf h x, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, Module.End.one_apply]
  simp only [affineHeightLeAdd, LinearMap.coe_mk, AddHom.coe_mk, hτ, Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Nat.card_pos.ne'), one_smul]

theorem submoduleInProof_610 (g : G) :
    ∀ f ∈ submoduleInProof_540 H τ, toFunMapAdd_31 (W := W) g f ∈ submoduleInProof_540 H τ := by
  intro f hf
  refine (submoduleIffMul_8 H τ).2 fun h x => ?_
  show f (h * x * g) = τ h (f (x * g))
  rw [mul_assoc]
  exact (submoduleIffMul_8 H τ).1 hf h (x * g)

noncomputable def representationSubmodule : Representation ℂ G (submoduleInProof_540 H τ) where
  toFun g := (toFunMapAdd_31 (W := W) g).restrict (submoduleInProof_610 H τ g)
  map_one' := by
    refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
    show f.1 (x * 1) = f.1 x
    rw [mul_one]
  map_mul' g₁ g₂ := by
    refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
    show f.1 (x * (g₁ * g₂)) = f.1 (x * g₁ * g₂)
    rw [mul_assoc]

theorem linearMapEqCard (g x : G) :
    LinearMap.proj x ∘ₗ (toFunMapAdd_31 g ∘ₗ affineHeightLeAdd H τ) ∘ₗ LinearMap.single ℂ (fun _ : G => W) x =
      (Nat.card H : ℂ)⁻¹ • ∑ h : H, if (h : G) * (x * g) = x then τ h⁻¹ else 0 := by
  refine LinearMap.ext fun w => ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_single,
    LinearMap.smul_apply, LinearMap.sum_apply]
  show (Nat.card H : ℂ)⁻¹ • ∑ h : H, τ h⁻¹ ((Pi.single x w : G → W) (h * (x * g))) = _
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Pi.single_apply]
  split_ifs <;> simp

theorem characterIdentity_3 [FiniteDimensional ℂ W] (g : G) :
    (representationSubmodule H τ).character g = subtypeToMonoidHom H τ.character g := by
  show LinearMap.trace ℂ _ ((toFunMapAdd_31 (W := W) g).restrict (submoduleInProof_610 H τ g)) = _
  rw [linearMapIdentity_53 _ _ _ (affineHeightLeAdd H τ) (submoduleMembership_140 H τ)
    (fun f hf => fIdentity_62 H τ hf), linearMapIdentity_35]
  simp only [linearMapEqCard, map_smul, map_sum, apply_ite (LinearMap.trace ℂ W), map_zero,
    smul_eq_mul]
  rw [subtypeToMonoidHom, ← Finset.mul_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.inv G)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (Equiv.inv H)]
  simp only [Equiv.inv_apply, inv_inv, Subgroup.coe_inv, mulIff_50]
  exact sumIdentity_585 H _ (fun h => τ.character h)

theorem mulIdentity_1061 {f : submoduleInProof_540 H τ} (hf : f ∈ (representationSubmodule H τ).invariants)
    (x g : G) : f.1 (x * g) = f.1 x := by
  have := congrArg (fun u : submoduleInProof_540 H τ => u.1 x) ((Representation.mem_invariants _ f).1 hf g)
  exact this

noncomputable def invariantsInProof : (representationSubmodule H τ).invariants ≃ₗ[ℂ] τ.invariants where
  toFun f := ⟨f.1.1 1, (Representation.mem_invariants _ _).2 fun h => by
    rw [← (submoduleIffMul_8 H τ).1 f.1.2 h 1, mul_one]
    simpa using mulIdentity_1061 H τ f.2 1 h⟩
  invFun w := ⟨⟨fun _ => w.1, (submoduleIffMul_8 H τ).2 fun h _ =>
      ((Representation.mem_invariants _ _).1 w.2 h).symm⟩,
    (Representation.mem_invariants _ _).2 fun _ => rfl⟩
  left_inv f := Subtype.ext (Subtype.ext (funext fun x => by
    show f.1.1 1 = f.1.1 x
    simpa using (mulIdentity_1061 H τ f.2 1 x).symm))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end CoeProjCoeSingleTheory

theorem submoduleCharacterIdentity : SubgroupFiniteDimensionalCondition := by
  intro G _ _ H W _ _ _ τ
  exact ⟨CoeProjCoeSingleTheory.submoduleInProof_540 H τ, inferInstance, inferInstance, inferInstance,
    CoeProjCoeSingleTheory.representationSubmodule H τ, CoeProjCoeSingleTheory.characterIdentity_3 H τ,
    LinearEquiv.finrank_eq (CoeProjCoeSingleTheory.invariantsInProof H τ)⟩

end ArtinLSeries
