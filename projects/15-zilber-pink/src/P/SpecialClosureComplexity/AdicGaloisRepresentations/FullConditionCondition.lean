import Mathlib
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ArtinLSeries

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisRepresentations
open Matrix PureShimura.L Module
open PureShimura.SpecialClosureComplexity (adjoinFiniteDimensional inlEqMvPolynomial IsComplToBilinCondition SubgroupCondition)

section
variable {n : ℕ}

theorem castHomIdentity_7 {L : LieLattice n} (K : Type) [Field K] [CharZero K] :
    isKillingDistinct L K = (isKillingDistinct L ℚ).map (Rat.castHom K) := by
  ext i j
  simp [isKillingDistinct]

theorem detNeZero_48 (D : Dt) (K : Type) [Field K] [CharZero K] : (isKillingDistinct D.L K).det ≠ 0 := by
  have hR : (isKillingDistinct D.L ℚ).det ≠ 0 := by
    intro h0
    have h1 : (isKillingDistinct D.L ℝ).det = 0 := by
      rw [castHomIdentity_7 (L := D.L) ℝ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    have := D.mem.2.det_pos
    rw [det_neg, det_mul, h1] at this
    simp at this
  rw [castHomIdentity_7 (L := D.L) K, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero _).2 hR

theorem uEqZero_10 (D : Dt) {K : Type} [Field K] [CharZero K] (u : MatrixMvPolynomialCondition D.n K)
    (h : ∀ y, (ad D.L K u * ad D.L K y).trace = 0) : u = 0 := by
  have hvImpl : u ᵥ* isKillingDistinct D.L K = 0 := by
    ext j
    have := h (Pi.single j 1)
    rw [← traceIdentity, dotProduct_mulVec, dotProduct_single, mul_one] at this
    simpa using this
  exact eq_zero_of_vecMul_eq_zero (detNeZero_48 D K) hvImpl

theorem mulIdentity_944 {L : LieLattice n} {K : Type} [Field K] (μ : FlipCondition n K) (hμ : ∀ z, μ * ad L K z = ad L K z * μ)
    (x : MatrixMvPolynomialCondition n K) : ad L K (μ *ᵥ x) = μ * ad L K x := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  simp only [Matrix.toLin'_apply]
  rw [mulVecDotProductEq, mulVec_mulVec, ← hμ z, ← mulVec_mulVec, ← mulVec_mulVec, mulVecDotProductEq x z, mulVec_neg]

theorem mulIdentity_1047 (D : Dt) (𝔱 : CoeffConstantZeroCondition D.n) (δ : FlipCondition D.n ℚ) (hc : D.cenImpl 𝔱 = 𝔱) (hδ : Lie.IsUnitCondition D.L δ)
    (hf : ∀ a ∈ 𝔱, δ *ᵥ a = a) (ω : FlipCondition D.n ℚ) (hω : ω ∈ W.TrdegOverCondition_2 D) : δ * ω = ω * δ := by
  have hIsTranscendenceBasisIff : ∀ t, t ∈ 𝔱 ↔ ∀ x ∈ 𝔱, ad D.L ℚ x *ᵥ t = 0 := by
    intro t
    conv_lhs => rw [← hc]
    simp [Dt.cenImpl, Submodule.mem_iInf]
  obtain ⟨δ', e⟩ := hδ.1.exists_right_inv
  have e' : δ' * δ = 1 := mul_eq_one_comm.1 e
  have hm : MvPolynomialIsHomogeneousCondition D.L δ := hδ.2
  have hm' : MvPolynomialIsHomogeneousCondition D.L δ' := hm.fderivIdentity e
  have hScIdentity_4 : ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω := hω
  set μ := δ * ω * δ' - ω with hμ
  have twoInProof : ∀ z, μ * ad D.L ℚ z = ad D.L ℚ z * μ := by
    intro z
    have h1 : δ * ω * δ' * ad D.L ℚ z = ad D.L ℚ z * (δ * ω * δ') := by
      rw [mul_assoc, hm' z, ← mul_assoc, mul_assoc δ, hScIdentity_4, ← mul_assoc, hm, mulVec_mulVec, e, one_mulVec]
      simp only [mul_assoc]
    rw [hμ, sub_mul, mul_sub, h1, hScIdentity_4]
  have kt : ∀ t ∈ 𝔱, μ *ᵥ t = 0 := by
    intro t ht
    have h1 : ω *ᵥ t ∈ 𝔱 := (hIsTranscendenceBasisIff _).2 fun x hx => by
      rw [mulVec_mulVec, ← hScIdentity_4, ← mulVec_mulVec, (hIsTranscendenceBasisIff t).1 ht x hx, mulVec_zero]
    have h2 : δ' *ᵥ t = t := by rw [← hf t ht, mulVec_mulVec, e', one_mulVec, hf t ht]
    rw [hμ, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h2, hf _ h1, sub_self]
  have sq : ∀ y, μ *ᵥ μ *ᵥ y = 0 := by
    intro y
    apply kt
    refine (hIsTranscendenceBasisIff _).2 fun x hx => ?_
    rw [mulVec_mulVec, ← twoInProof, ← mulVec_mulVec, mulVecDotProductEq, mulVec_neg, mulVec_mulVec, twoInProof, ← mulVec_mulVec, kt x hx,
      mulVec_zero, neg_zero]
  have mm : μ * μ = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro y
    simp only [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply, ← mulVec_mulVec]
    exact sq y
  have zero : ∀ x, μ *ᵥ x = 0 := by
    intro x
    apply uEqZero_10 D
    intro y
    rw [mulIdentity_944 μ twoInProof, mul_assoc]
    have c2 : μ * (ad D.L ℚ x * ad D.L ℚ y) = ad D.L ℚ x * ad D.L ℚ y * μ := by
      rw [← mul_assoc, twoInProof, mul_assoc, twoInProof, mul_assoc]
    have hn : IsNilpotent (μ * (ad D.L ℚ x * ad D.L ℚ y)) := by
      obtain ⟨B, hB⟩ : ∃ B, B = ad D.L ℚ x * ad D.L ℚ y := ⟨_, rfl⟩
      rw [← hB] at c2 ⊢
      refine ⟨2, ?_⟩
      calc (μ * B) ^ 2 = μ * (B * μ) * B := by rw [pow_two]; simp only [mul_assoc]
        _ = μ * (μ * B) * B := by rw [← c2]
        _ = 0 := by rw [← mul_assoc, mm, zero_mul, zero_mul]
    exact (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
  have valueNeZero_2 : μ = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro y
    simpa using zero y
  have h3 : δ * ω * δ' = ω := sub_eq_zero.1 (hμ ▸ valueNeZero_2)
  calc δ * ω = δ * ω * δ' * δ := by rw [mul_assoc (δ * ω), e', mul_one]
    _ = ω * δ := by rw [h3]

end

def FullConditionCarrier {n : ℕ} (_L : LieLattice n) : Type := Fin n → ℂ

section
variable {n : ℕ} (L : LieLattice n)

theorem addIdentity_1264 (x y z : Fin n → ℂ) : ad L ℂ (x + y) *ᵥ z = ad L ℂ x *ᵥ z + ad L ℂ y *ᵥ z := by
  rw [matrixIdentity_13, map_add, add_mulVec]
  rfl

theorem addIdentity_1280 (x y z : Fin n → ℂ) :
    ad L ℂ x *ᵥ ad L ℂ y *ᵥ z = ad L ℂ (ad L ℂ x *ᵥ y) *ᵥ z + ad L ℂ y *ᵥ ad L ℂ x *ᵥ z := by
  rw [mulIdentity_3, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  abel

instance instAddCommGroupInProof_4 : AddCommGroup (FullConditionCarrier L) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance instLieRingInProof_2 : LieRing (FullConditionCarrier L) :=
  { (inferInstance : AddCommGroup (FullConditionCarrier L)) with
    bracket := fun x y => (ad L ℂ x *ᵥ y : Fin n → ℂ)
    add_lie := fun x y z => addIdentity_1264 L x y z
    lie_add := fun x y z => mulVec_add (ad L ℂ x) y z
    lie_self := fun x => valueEqZero_5 (L := L) (R := ℂ) x
    leibniz_lie := fun x y z => addIdentity_1280 L x y z }
instance instModuleInProof_6 : Module ℂ (FullConditionCarrier L) := inferInstanceAs (Module ℂ (Fin n → ℂ))
instance instLieAlgebraInProof_2 : LieAlgebra ℂ (FullConditionCarrier L) where
  lie_smul := fun c x y => mulVec_smul (ad L ℂ x) c y
instance instFiniteDimensional_3 : FiniteDimensional ℂ (FullConditionCarrier L) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))

def toFunInvFun_33 : (Fin n → ℂ) ≃ₗ[ℂ] FullConditionCarrier L where
  toFun := id
  invFun := id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem fullConditionEq (x y : Fin n → ℂ) : ⁅toFunInvFun_33 L x, toFunInvFun_33 L y⁆ = toFunInvFun_33 L (ad L ℂ x *ᵥ y) := rfl

theorem killingFormEqTrace_2 (x y : Fin n → ℂ) :
    killingForm ℂ (FullConditionCarrier L) (toFunInvFun_33 L x) (toFunInvFun_33 L y) = (ad L ℂ x * ad L ℂ y).trace := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ ((Pi.basisFun ℂ (Fin n)).map (toFunInvFun_33 L))]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, Basis.map_apply, Basis.map_repr]
  simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, Pi.basisFun_apply]
  rw [fullConditionEq, fullConditionEq, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Pi.basisFun_repr, mulVec_mulVec,
    mulVec_single_one]
  rfl
end

theorem lieAlgebraIsKilling_11 (D : Dt) : LieAlgebra.IsKilling ℂ (FullConditionCarrier D.L) := by
  refine ⟨?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [LieSubmodule.mem_bot]
  rw [LieIdeal.mem_killingCompl] at hx
  have h0 : (toFunInvFun_33 D.L).symm x = 0 := by
    apply uEqZero_10 D (K := ℂ)
    intro y
    have := hx (toFunInvFun_33 D.L y) (LieSubmodule.mem_top _)
    rw [← (toFunInvFun_33 D.L).apply_symm_apply x, killingFormEqTrace_2, Matrix.trace_mul_comm] at this
    exact this
  simpa using congrArg (toFunInvFun_33 D.L) h0

instance instLieAlgebraIsKilling_2 (D : Dt) : LieAlgebra.IsKilling ℂ (FullConditionCarrier D.L) := lieAlgebraIsKilling_11 D

section
variable (D : Dt)
local notation "𝕍" => FullConditionCarrier D.L

def lieIdeal : Set (LieIdeal ℂ 𝕍) := {I | IsAtom I}

theorem lieIdeal_2 : (lieIdeal D).Finite :=
  WellFoundedGT.finite_of_sSupIndep LieAlgebra.IsSemisimple.sSupIndep_isAtom

theorem sSupEqTop : sSup (lieIdeal D) = ⊤ := LieAlgebra.IsSemisimple.sSup_atoms_eq_top

theorem isComplSubmodule_2 (I : LieIdeal ℂ 𝕍) : IsCompl (I : Submodule ℂ 𝕍) (I.killingCompl : Submodule ℂ 𝕍) :=
  (LieSubmodule.isCompl_toSubmodule).2 I.isCompl_killingCompl

def submoduleProjection (I : LieIdeal ℂ 𝕍) : 𝕍 →ₗ[ℂ] 𝕍 := Submodule.projection _ _ (isComplSubmodule_2 D I)

variable {D}

theorem submoduleProjectionEqX {I : LieIdeal ℂ 𝕍} {x : 𝕍} (h : x ∈ I) : submoduleProjection D I x = x :=
  Submodule.projection_apply_of_mem_left _ h

theorem submoduleProjectionEqZero {I : LieIdeal ℂ 𝕍} {x : 𝕍} (h : x ∈ I.killingCompl) : submoduleProjection D I x = 0 :=
  Submodule.projection_apply_of_mem_right _ h

theorem submoduleProjectionMemI (I : LieIdeal ℂ 𝕍) (x : 𝕍) : submoduleProjection D I x ∈ I := Submodule.projection_apply_mem _ x

theorem submoduleProjectionMemKillingCompl (I : LieIdeal ℂ 𝕍) (x : 𝕍) : x - submoduleProjection D I x ∈ I.killingCompl := Submodule.sub_projection_mem _ x

theorem submoduleProjectionIdentity (I : LieIdeal ℂ 𝕍) (a x : 𝕍) : submoduleProjection D I ⁅a, x⁆ = ⁅a, submoduleProjection D I x⁆ := by
  have e : x = submoduleProjection D I x + (x - submoduleProjection D I x) := by abel
  conv_lhs => rw [e, lie_add, map_add]
  rw [submoduleProjectionEqX (I.lie_mem (submoduleProjectionMemI I x)), submoduleProjectionEqZero (I.killingCompl.lie_mem (submoduleProjectionMemKillingCompl I x)), add_zero]

theorem yEqZero_25 {y : 𝕍} (h : ∀ z : 𝕍, ⁅y, z⁆ = 0) : y = 0 := by
  have : y ∈ LieIdeal.killingCompl ℂ 𝕍 ⊤ := by
    rw [LieIdeal.mem_killingCompl]
    intro z _
    rw [killingForm_apply_apply]
    have : LieAlgebra.ad ℂ 𝕍 y = 0 := LinearMap.ext fun w => by rw [LieAlgebra.ad_apply, h]; rfl
    rw [this, LinearMap.comp_zero, map_zero]
  rw [LieAlgebra.IsKilling.killingCompl_top_eq_bot] at this
  exact (LieSubmodule.mem_bot y).1 this

theorem jLeKillingCompl {I J : LieIdeal ℂ 𝕍} (hI : I ∈ lieIdeal D) (hJImpl : J ∈ lieIdeal D) (h : I ≠ J) :
    J ≤ I.killingCompl := by
  have hd : I ⊓ J = ⊥ := disjoint_iff.1 (IsAtom.disjoint_of_ne hI hJImpl h)
  intro y hy
  rw [LieIdeal.mem_killingCompl]
  intro x hx
  rw [killingForm_apply_apply]
  have : LieAlgebra.ad ℂ 𝕍 x ∘ₗ LieAlgebra.ad ℂ 𝕍 y = 0 := LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, LinearMap.zero_apply]
    have l1 : ⁅y, z⁆ ∈ J := by rw [← lie_skew]; exact J.neg_mem (J.lie_mem hy)
    have l2Impl : ⁅x, ⁅y, z⁆⁆ ∈ I := by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hx)
    have h1 : ⁅x, ⁅y, z⁆⁆ ∈ I ⊓ J := ⟨l2Impl, J.lie_mem l1⟩
    rw [hd] at h1
    exact (LieSubmodule.mem_bot _).1 h1
  rw [this, map_zero]

theorem gEqH_5 {g h : 𝕍 →ₗ[ℂ] 𝕍} (e : ∀ K ∈ lieIdeal D, ∀ x ∈ K, g x = h x) : g = h := by
  have : (⊤ : Submodule ℂ 𝕍) ≤ LinearMap.eqLocus g h := by
    rw [← LieSubmodule.top_toSubmodule (R := ℂ) (L := 𝕍) (M := 𝕍), ← sSupEqTop D, LieSubmodule.sSup_toSubmodule]
    refine sSup_le ?_
    rintro _ ⟨K, hK, rfl⟩ x hx
    exact e K hK x hx
  exact LinearMap.ext fun x => this (Submodule.mem_top (x := x))

theorem lieIdealEqLinearMap : ∑ I ∈ (lieIdeal_2 D).toFinset, submoduleProjection D I = LinearMap.id := by
  apply gEqH_5
  intro K hK x hx
  rw [LinearMap.sum_apply, Finset.sum_eq_single K, submoduleProjectionEqX hx, LinearMap.id_apply]
  · intro I hI hIK
    exact submoduleProjectionEqZero (jLeKillingCompl ((lieIdeal_2 D).mem_toFinset.1 hI) hK hIK hx)
  · intro h
    exact absurd ((lieIdeal_2 D).mem_toFinset.2 hK) h

theorem submoduleProjectionEqZero_2 {I J : LieIdeal ℂ 𝕍} (hI : I ∈ lieIdeal D) (hJImpl : J ∈ lieIdeal D) (h : I ≠ J) :
    submoduleProjection D I ∘ₗ submoduleProjection D J = 0 :=
  LinearMap.ext fun x => submoduleProjectionEqZero (jLeKillingCompl hI hJImpl h (submoduleProjectionMemI J x))
end

section
variable {D : Dt}
local notation "𝕍" => FullConditionCarrier D.L
local notation "𝕛" => toFunInvFun_33 D.L

theorem aEqB_144 {A B : FlipCondition D.n ℂ} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by simpa using h x)

theorem fullConditionEq_2 (a : MatrixMvPolynomialCondition D.n ℂ) (v : 𝕍) : (𝕛).symm ⁅𝕛 a, v⁆ = ad D.L ℂ a *ᵥ (𝕛).symm v := rfl

def linearMapToMatrix_3 (I : LieIdeal ℂ 𝕍) : FlipCondition D.n ℂ :=
  LinearMap.toMatrix' ((𝕛).symm.toLinearMap ∘ₗ submoduleProjection D I ∘ₗ (𝕛).toLinearMap)

theorem submoduleProjectionIdentity_2 (I : LieIdeal ℂ 𝕍) (x : MatrixMvPolynomialCondition D.n ℂ) : linearMapToMatrix_3 I *ᵥ x = (𝕛).symm (submoduleProjection D I (𝕛 x)) := by
  rw [linearMapToMatrix_3, LinearMap.toMatrix'_mulVec]
  rfl

def submoduleComapInProof (I : LieIdeal ℂ 𝕍) : adjoinFiniteDimensional D.n ℂ := (I : Submodule ℂ 𝕍).comap (𝕛).toLinearMap

theorem submoduleComapIff_2 {I : LieIdeal ℂ 𝕍} {x : MatrixMvPolynomialCondition D.n ℂ} : x ∈ submoduleComapInProof I ↔ 𝕛 x ∈ I := Iff.rfl

theorem topIff_8 (W : adjoinFiniteDimensional D.n ℂ) : inlEqMvPolynomial D.L W = ⊤ ↔ ∀ b ∈ W, ∀ x, ad D.L ℂ b *ᵥ x ∈ W := by
  rw [Submodule.eq_top_iff']
  simp only [inlEqMvPolynomial, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]
  exact ⟨fun h b hb x => h x b hb, fun h x b hb => h b hb x⟩

theorem submoduleComapEqTop (I : LieIdeal ℂ 𝕍) : inlEqMvPolynomial D.L (submoduleComapInProof I) = ⊤ := by
  rw [topIff_8]
  intro b hb x
  rw [submoduleComapIff_2]
  show ⁅𝕛 b, 𝕛 x⁆ ∈ I
  rw [← lie_skew]
  exact I.neg_mem (I.lie_mem hb)

def lieIdeal_3 (W : adjoinFiniteDimensional D.n ℂ) (hW : inlEqMvPolynomial D.L W = ⊤) : LieIdeal ℂ 𝕍 :=
  { (W.map (𝕛).toLinearMap) with
    lie_mem := fun {x m} hm => by
      obtain ⟨w, hw, rfl⟩ := hm
      refine ⟨ad D.L ℂ ((𝕛).symm x) *ᵥ w, ?_, rfl⟩
      rw [mulVecDotProductEq]
      exact W.neg_mem ((topIff_8 W).1 hW w hw _) }

theorem lieIdealIff {W : adjoinFiniteDimensional D.n ℂ} {hW : inlEqMvPolynomial D.L W = ⊤} {v : 𝕍} : v ∈ lieIdeal_3 W hW ↔ (𝕛).symm v ∈ W := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro h
    exact ⟨_, h, (𝕛).apply_symm_apply v⟩

theorem submoduleComapEqW (W : adjoinFiniteDimensional D.n ℂ) (hW : inlEqMvPolynomial D.L W = ⊤) : submoduleComapInProof (lieIdeal_3 W hW) = W := by
  ext x
  rw [submoduleComapIff_2, lieIdealIff, LinearEquiv.symm_apply_apply]

theorem submoduleComapIffBot {I : LieIdeal ℂ 𝕍} : submoduleComapInProof I = ⊥ ↔ I = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro v hvImpl
    have : (𝕛).symm v ∈ submoduleComapInProof I := by rw [submoduleComapIff_2, LinearEquiv.apply_symm_apply]; exact hvImpl
    rw [h, Submodule.mem_bot] at this
    rw [LieSubmodule.mem_bot, ← (𝕛).apply_symm_apply v, this, map_zero]
  · rintro rfl
    ext x
    simp [submoduleComapIff_2]

theorem submoduleComapIff {I J : LieIdeal ℂ 𝕍} : submoduleComapInProof I ≤ submoduleComapInProof J ↔ I ≤ J := by
  constructor
  · intro h v hvImpl
    have := h (show (𝕛).symm v ∈ submoduleComapInProof I by rw [submoduleComapIff_2, LinearEquiv.apply_symm_apply]; exact hvImpl)
    rwa [submoduleComapIff_2, LinearEquiv.apply_symm_apply] at this
  · intro h x hx
    exact h hx

theorem isAtomIffMinimal (I : LieIdeal ℂ 𝕍) : IsAtom I ↔ Minimal (fun W => W ≠ ⊥ ∧ inlEqMvPolynomial D.L W = ⊤) (submoduleComapInProof I) := by
  constructor
  · intro hI
    refine ⟨⟨fun h => hI.1 (submoduleComapIffBot.1 h), submoduleComapEqTop I⟩, fun W hW hle => ?_⟩
    have hJImpl : lieIdeal_3 W hW.2 ≤ I := by rw [← submoduleComapIff, submoduleComapEqW]; exact hle
    rcases hI.le_iff.1 hJImpl with h | h
    · exact absurd (by rw [← submoduleComapEqW W hW.2, h, submoduleComapIffBot]) hW.1
    · rw [← h, submoduleComapEqW]
  · intro hm
    refine ⟨fun h => hm.1.1 (submoduleComapIffBot.2 h), fun J hJImpl => ?_⟩
    by_contra h
    have := hm.2 ⟨fun h' => h (submoduleComapIffBot.1 h'), submoduleComapEqTop J⟩ (submoduleComapIff.2 hJImpl.le)
    exact hJImpl.not_ge (submoduleComapIff.1 this)

theorem linearMapEqSubmoduleComap (I : LieIdeal ℂ 𝕍) : LinearMap.range (linearMapToMatrix_3 I).mulVecLin = submoduleComapInProof I := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, submoduleProjectionIdentity_2, submoduleComapIff_2, LinearEquiv.apply_symm_apply]
    exact submoduleProjectionMemI I _
  · intro x hx
    refine ⟨x, ?_⟩
    rw [Matrix.mulVecLin_apply, submoduleProjectionIdentity_2, submoduleProjectionEqX (x := 𝕛 x) hx, LinearEquiv.symm_apply_apply]

theorem subgroupCondition_9 {I : LieIdeal ℂ 𝕍} (hI : I ∈ lieIdeal D) : SubgroupCondition D (linearMapToMatrix_3 I) := by
  refine ⟨aEqB_144 fun x => ?_, fun a => aEqB_144 fun x => ?_, ?_⟩
  · rw [← mulVec_mulVec, submoduleProjectionIdentity_2, submoduleProjectionIdentity_2, LinearEquiv.apply_symm_apply, submoduleProjectionEqX (submoduleProjectionMemI I _)]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, submoduleProjectionIdentity_2, submoduleProjectionIdentity_2, ← fullConditionEq_2]
    congr 1
    rw [← submoduleProjectionIdentity]
    rfl
  · rw [IsComplToBilinCondition, linearMapEqSubmoduleComap]
    exact (isAtomIffMinimal I).1 hI
end

section
variable {D : Dt}
local notation "𝕍" => FullConditionCarrier D.L
local notation "𝕛" => toFunInvFun_33 D.L

theorem existsLieIdeal {ε : FlipCondition D.n ℂ} (h : SubgroupCondition D ε) : ∃ I ∈ lieIdeal D, ε = linearMapToMatrix_3 I := by
  obtain ⟨hidImpl, hc, hm⟩ := h
  have hm' : Minimal (fun V => V ≠ ⊥ ∧ inlEqMvPolynomial D.L V = ⊤) (LinearMap.range ε.mulVecLin) := hm
  have hW : inlEqMvPolynomial D.L (LinearMap.range ε.mulVecLin) = ⊤ := hm'.1.2
  have hI : lieIdeal_3 _ hW ∈ lieIdeal D := (isAtomIffMinimal _).2 (by rw [submoduleComapEqW]; exact hm')
  refine ⟨_, hI, ?_⟩
  let f : 𝕍 →ₗ[ℂ] 𝕍 := (𝕛).toLinearMap ∘ₗ Matrix.toLin' ε ∘ₗ (𝕛).symm.toLinearMap
  have stepSub : ∀ v, f v = 𝕛 (ε *ᵥ (𝕛).symm v) := fun v => rfl
  have fb : ∀ a v : 𝕍, f ⁅a, v⁆ = ⁅a, f v⁆ := by
    intro a v
    show 𝕛 (ε *ᵥ (ad D.L ℂ ((𝕛).symm a) *ᵥ (𝕛).symm v)) = 𝕛 (ad D.L ℂ ((𝕛).symm a) *ᵥ (ε *ᵥ (𝕛).symm v))
    rw [mulVec_mulVec, hc, ← mulVec_mulVec]
  have modelInProof_50 : ∀ u v : 𝕍, f ⁅u, v⁆ = ⁅f u, v⁆ := by
    intro u v
    rw [← lie_skew, map_neg, fb, lie_skew]
  have infinitePlaceInProof_42 : ∀ v, f v ∈ lieIdeal_3 _ hW := fun v => by
    rw [lieIdealIff, stepSub, LinearEquiv.symm_apply_apply]
    exact ⟨_, rfl⟩
  have rangeIdentity_3 : ∀ v, f (f v) = f v := fun v => by
    rw [stepSub, stepSub, LinearEquiv.symm_apply_apply, mulVec_mulVec, hidImpl]
  have fix : ∀ v ∈ lieIdeal_3 _ hW, f v = v := by
    intro v hvImpl
    rw [lieIdealIff] at hvImpl
    obtain ⟨w, hw⟩ := hvImpl
    have e1 : (𝕛).symm v = ε *ᵥ w := hw.symm
    rw [stepSub, e1, mulVec_mulVec, hidImpl, ← e1, LinearEquiv.apply_symm_apply]
  have key : f = submoduleProjection D (lieIdeal_3 _ hW) := by
    apply gEqH_5
    intro K hK x hx
    by_cases hKI : K = lieIdeal_3 _ hW
    · subst hKI
      rw [fix x hx, submoduleProjectionEqX hx]
    · rw [submoduleProjectionEqZero (jLeKillingCompl hI hK (Ne.symm hKI) hx)]
      apply yEqZero_25
      intro z
      have ez : z = f z + (z - f z) := by abel
      rw [ez, lie_add]
      have h1 : ⁅f x, f z⁆ = 0 := by
        rw [← modelInProof_50]
        have m : ⁅x, f z⁆ ∈ K ⊓ lieIdeal_3 _ hW :=
          ⟨by rw [← lie_skew]; exact K.neg_mem (K.lie_mem hx), (lieIdeal_3 _ hW).lie_mem (infinitePlaceInProof_42 z)⟩
        rw [disjoint_iff.1 (IsAtom.disjoint_of_ne hK hI hKI)] at m
        rw [(LieSubmodule.mem_bot _).1 m, map_zero]
      have h2 : ⁅f x, z - f z⁆ = 0 := by
        rw [← modelInProof_50, fb, map_sub, rangeIdentity_3, sub_self, lie_zero]
      rw [h1, h2, add_zero]
  apply aEqB_144
  intro x
  rw [submoduleProjectionIdentity_2, ← key, stepSub, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem iEqJ_30 {I J : LieIdeal ℂ 𝕍} (h : linearMapToMatrix_3 I = linearMapToMatrix_3 J) : I = J := by
  have := congrArg (fun A : FlipCondition D.n ℂ => LinearMap.range A.mulVecLin) h
  simp only [linearMapEqSubmoduleComap] at this
  exact le_antisymm (submoduleComapIff.1 this.le) (submoduleComapIff.1 this.ge)

theorem lieIdealEqOne : ∑ I ∈ (lieIdeal_2 D).toFinset, linearMapToMatrix_3 I = 1 := by
  apply aEqB_144
  intro x
  rw [← Matrix.toLin'_apply, map_sum, LinearMap.sum_apply]
  simp only [Matrix.toLin'_apply, submoduleProjectionIdentity_2]
  rw [← map_sum, ← LinearMap.sum_apply, lieIdealEqLinearMap, LinearMap.id_apply, LinearEquiv.symm_apply_apply, one_mulVec]

theorem mulEqZero_75 {I J : LieIdeal ℂ 𝕍} (hI : I ∈ lieIdeal D) (hJImpl : J ∈ lieIdeal D) (h : I ≠ J) :
    linearMapToMatrix_3 I * linearMapToMatrix_3 J = 0 := by
  apply aEqB_144
  intro x
  rw [← mulVec_mulVec, submoduleProjectionIdentity_2, submoduleProjectionIdentity_2, LinearEquiv.apply_symm_apply, zero_mulVec]
  have := LinearMap.congr_fun (submoduleProjectionEqZero_2 hI hJImpl h) (𝕛 x)
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at this
  rw [this, map_zero]
end

section
variable {D : Dt}
local notation "𝕍" => FullConditionCarrier D.L
local notation "𝕛" => toFunInvFun_33 D.L

theorem matrixSumApplyGt {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : MatrixMvPolynomialCondition D.n R) :
    (ad D.L R x).map φ = ad D.L S (fun i => φ (x i)) := by
  ext i j
  simp [ad, Matrix.sum_apply, map_sum, map_mul, Matrix.map_apply]

theorem matrixIdentity_1045 {ω : FlipCondition D.n ℚ} (hω : ω ∈ W.TrdegOverCondition_2 D) (a : MatrixMvPolynomialCondition D.n ℂ) :
    InvariantKernel.matrixInProof_8 ω * ad D.L ℂ a = ad D.L ℂ a * InvariantKernel.matrixInProof_8 ω := by
  have hb : ∀ z : MatrixMvPolynomialCondition D.n ℚ, InvariantKernel.matrixInProof_8 ω * ad D.L ℂ (fun i => (z i : ℂ)) = ad D.L ℂ (fun i => (z i : ℂ)) * InvariantKernel.matrixInProof_8 ω := by
    intro z
    have e : ad D.L ℂ (fun i => (z i : ℂ)) = (ad D.L ℚ z).map (Rat.castHom ℂ) := by rw [matrixSumApplyGt]; rfl
    have em : InvariantKernel.matrixInProof_8 ω = ω.map (Rat.castHom ℂ) := rfl
    rw [e, em, ← Matrix.map_mul, ← Matrix.map_mul, hω z]
  rw [pi_eq_sum_univ a]
  simp only [matrixIdentity_13, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have := hb (fun j => if i = j then 1 else 0)
  simp only [apply_ite, Rat.cast_one, Rat.cast_zero, matrixIdentity_13] at this
  exact this

def toLinearMapMatrix (X : FlipCondition D.n ℂ) : 𝕍 →ₗ[ℂ] 𝕍 := (𝕛).toLinearMap ∘ₗ Matrix.toLin' X ∘ₗ (𝕛).symm.toLinearMap

theorem fullConditionEq_3 (X : FlipCondition D.n ℂ) (v : 𝕍) : toLinearMapMatrix X v = 𝕛 (X *ᵥ (𝕛).symm v) := rfl

theorem mulVecMulVecEq_4 {X : FlipCondition D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) (a v : 𝕍) :
    toLinearMapMatrix X ⁅a, v⁆ = ⁅a, toLinearMapMatrix X v⁆ := by
  show 𝕛 (X *ᵥ (ad D.L ℂ ((𝕛).symm a) *ᵥ (𝕛).symm v)) = 𝕛 (ad D.L ℂ ((𝕛).symm a) *ᵥ (X *ᵥ (𝕛).symm v))
  rw [mulVec_mulVec, hX, ← mulVec_mulVec]

theorem lieSkewMapNegEq {X : FlipCondition D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) (u v : 𝕍) :
    toLinearMapMatrix X ⁅u, v⁆ = ⁅toLinearMapMatrix X u, v⁆ := by
  rw [← lie_skew, map_neg, mulVecMulVecEq_4 hX, lie_skew]

theorem submoduleProjectionEqZero_3 {K : LieIdeal ℂ 𝕍} {u : 𝕍} (h : ∀ w ∈ K, ⁅u, w⁆ = 0) : submoduleProjection D K u = 0 := by
  apply yEqZero_25
  intro z
  have ez : z = submoduleProjection D K z + (z - submoduleProjection D K z) := by abel
  rw [ez, lie_add]
  have h1 : ⁅submoduleProjection D K u, submoduleProjection D K z⁆ = 0 := by
    have euImpl : submoduleProjection D K u = u - (u - submoduleProjection D K u) := by abel
    rw [euImpl, sub_lie, h _ (submoduleProjectionMemI K z)]
    have m : ⁅u - submoduleProjection D K u, submoduleProjection D K z⁆ ∈ K ⊓ K.killingCompl :=
      ⟨K.lie_mem (submoduleProjectionMemI K z), by rw [← lie_skew]; exact K.killingCompl.neg_mem (K.killingCompl.lie_mem (submoduleProjectionMemKillingCompl K u))⟩
    rw [disjoint_iff.1 K.isCompl_killingCompl.disjoint] at m
    rw [(LieSubmodule.mem_bot _).1 m, sub_zero]
  have h2 : ⁅submoduleProjection D K u, z - submoduleProjection D K z⁆ = 0 := by
    have m : ⁅submoduleProjection D K u, z - submoduleProjection D K z⁆ ∈ K ⊓ K.killingCompl :=
      ⟨by rw [← lie_skew]; exact K.neg_mem (K.lie_mem (submoduleProjectionMemI K u)), K.killingCompl.lie_mem (submoduleProjectionMemKillingCompl K z)⟩
    rw [disjoint_iff.1 K.isCompl_killingCompl.disjoint] at m
    exact (LieSubmodule.mem_bot _).1 m
  rw [h1, h2, add_zero]

theorem iMembership_4 {X : FlipCondition D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) {I : LieIdeal ℂ 𝕍} (hI : I ∈ lieIdeal D)
    {x : 𝕍} (hx : x ∈ I) : toLinearMapMatrix X x ∈ I := by
  have e : toLinearMapMatrix X x = ∑ K ∈ (lieIdeal_2 D).toFinset, submoduleProjection D K (toLinearMapMatrix X x) := by
    rw [← LinearMap.sum_apply, lieIdealEqLinearMap, LinearMap.id_apply]
  rw [e, Finset.sum_eq_single I]
  · exact submoduleProjectionMemI I _
  · intro K hK hKI
    apply submoduleProjectionEqZero_3
    intro w hw
    rw [← lieSkewMapNegEq hX]
    have m : ⁅x, w⁆ ∈ I ⊓ K := ⟨by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hx), K.lie_mem hw⟩
    rw [disjoint_iff.1 (IsAtom.disjoint_of_ne hI ((lieIdeal_2 D).mem_toFinset.1 hK) (Ne.symm hKI))] at m
    rw [(LieSubmodule.mem_bot _).1 m, map_zero]
  · intro h
    exact absurd ((lieIdeal_2 D).mem_toFinset.2 hI) h

theorem existsLieSubmoduleToSubmodule {X : FlipCondition D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) {I : LieIdeal ℂ 𝕍}
    (hI : I ∈ lieIdeal D) : ∃ c : ℂ, ∀ x ∈ I, toLinearMapMatrix X x = c • x := by
  have hinv : ∀ x ∈ LieSubmodule.toSubmodule I, toLinearMapMatrix X x ∈ LieSubmodule.toSubmodule I := fun x hx => iMembership_4 hX hI hx
  have hnt : Nontrivial (LieSubmodule.toSubmodule I) := by
    rw [Submodule.nontrivial_iff_ne_bot, ne_eq, LieSubmodule.toSubmodule_eq_bot]
    exact hI.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((toLinearMapMatrix X).restrict hinv)
  obtain ⟨v, hvImpl⟩ := hc.exists_hasEigenvector
  let E : LieIdeal ℂ 𝕍 :=
    { toSubmodule := LieSubmodule.toSubmodule I ⊓ LinearMap.ker (toLinearMapMatrix X - c • LinearMap.id)
      lie_mem := fun {a m} hm => by
        obtain ⟨h1, h2⟩ := hm
        refine ⟨I.lie_mem h1, ?_⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero] at h2 ⊢
        rw [mulVecMulVecEq_4 hX, h2, lie_smul] }
  have hE : E ≤ I := fun x hx => hx.1
  have hE0 : E ≠ ⊥ := by
    intro h
    have hm : (v : 𝕍) ∈ E := by
      refine ⟨v.2, ?_⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero]
      exact congrArg Subtype.val hvImpl.apply_eq_smul
    rw [h, LieSubmodule.mem_bot] at hm
    exact hvImpl.2 (Subtype.ext hm)
  have dependsOnInProof_18 : E = I := (hI.le_iff.1 hE).resolve_left hE0
  refine ⟨c, fun x hx => ?_⟩
  have : x ∈ E := dependsOnInProof_18 ▸ hx
  have h2 := this.2
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at h2
  exact h2
end

section
variable {D : Dt}
local notation "𝕍" => FullConditionCarrier D.L
local notation "𝕛" => toFunInvFun_33 D.L

def SubmoduleComapCondition (I : LieIdeal ℂ 𝕍) (X : FlipCondition D.n ℂ) (c : ℂ) : Prop := ∀ x ∈ submoduleComapInProof I, X *ᵥ x = c • x

theorem existsLinearEquivSymmApplyApply {X : FlipCondition D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) {I : LieIdeal ℂ 𝕍}
    (hI : I ∈ lieIdeal D) : ∃ c, SubmoduleComapCondition I X c := by
  obtain ⟨c, hc⟩ := existsLieSubmoduleToSubmodule hX hI
  refine ⟨c, fun x hx => ?_⟩
  have h1 := congrArg (𝕛).symm (hc _ (submoduleComapIff_2.1 hx))
  rw [fullConditionEq_3, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, map_smul,
    LinearEquiv.symm_apply_apply] at h1
  exact h1

theorem xEqY_77 {X Y : FlipCondition D.n ℂ} (h : ∀ K ∈ lieIdeal D, ∀ x ∈ submoduleComapInProof K, X *ᵥ x = Y *ᵥ x) : X = Y := by
  have e : toLinearMapMatrix X = toLinearMapMatrix Y := gEqH_5 fun K hK v hvImpl => by
    rw [fullConditionEq_3, fullConditionEq_3, h K hK _ (by rw [submoduleComapIff_2, LinearEquiv.apply_symm_apply]; exact hvImpl)]
  apply aEqB_144
  intro x
  have := LinearMap.congr_fun e (𝕛 x)
  rw [fullConditionEq_3, fullConditionEq_3, LinearEquiv.symm_apply_apply] at this
  exact (𝕛).injective this

theorem linearEquivSymmApplyApply (I : LieIdeal ℂ 𝕍) : SubmoduleComapCondition I (linearMapToMatrix_3 I) 1 := fun x hx => by
  rw [submoduleProjectionIdentity_2, submoduleProjectionEqX (x := 𝕛 x) hx, LinearEquiv.symm_apply_apply, one_smul]

theorem mapZeroZeroSmul {I K : LieIdeal ℂ 𝕍} (hI : I ∈ lieIdeal D) (hK : K ∈ lieIdeal D) (h : K ≠ I) : SubmoduleComapCondition K (linearMapToMatrix_3 I) 0 :=
  fun x hx => by
    rw [submoduleProjectionIdentity_2, submoduleProjectionEqZero (jLeKillingCompl hI hK (Ne.symm h) (submoduleComapIff_2.1 hx)), map_zero, zero_smul]

theorem sumIdentity_676 {ι : Type} (s : Finset ι) (A : ι → FlipCondition D.n ℂ) (x : MatrixMvPolynomialCondition D.n ℂ) :
    (∑ i ∈ s, A i) *ᵥ x = ∑ i ∈ s, A i *ᵥ x := by
  rw [← Matrix.toLin'_apply, map_sum, LinearMap.sum_apply]
  rfl

theorem matrixMemSubmodule_7 {ω : FlipCondition D.n ℚ} (hω : ω ∈ W.TrdegOverCondition_2 D) :
    InvariantKernel.matrixInProof_8 ω ∈ Submodule.span ℂ (((lieIdeal_2 D).toFinset.image linearMapToMatrix_3 : Finset (FlipCondition D.n ℂ)) : Set (FlipCondition D.n ℂ)) := by
  classical
  have hX := matrixIdentity_1045 hω
  have ex : ∀ I : LieIdeal ℂ 𝕍, ∃ c, I ∈ lieIdeal D → SubmoduleComapCondition I (InvariantKernel.matrixInProof_8 ω) c := by
    intro I
    by_cases hI : I ∈ lieIdeal D
    · obtain ⟨c, hc⟩ := existsLinearEquivSymmApplyApply hX hI
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hI⟩
  choose c hc using ex
  have e : InvariantKernel.matrixInProof_8 ω = ∑ I ∈ (lieIdeal_2 D).toFinset, c I • linearMapToMatrix_3 I := by
    apply xEqY_77
    intro K hK x hx
    rw [sumIdentity_676, hc K hK x hx, Finset.sum_eq_single K]
    · rw [smul_mulVec, linearEquivSymmApplyApply K x hx, one_smul]
    · intro I hI hIK
      rw [smul_mulVec, mapZeroZeroSmul ((lieIdeal_2 D).mem_toFinset.1 hI) hK (Ne.symm hIK) x hx, zero_smul, smul_zero]
    · intro h
      exact absurd ((lieIdeal_2 D).mem_toFinset.2 hK) h
  rw [e]
  refine Submodule.sum_mem _ fun I hI => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rw [Finset.coe_image]
  exact ⟨I, hI, rfl⟩

theorem xMemSubmodule_19 {X : FlipCondition D.n ℂ}
    (hX : ∀ z : MatrixMvPolynomialCondition D.n ℚ, X * (ad D.L ℚ z).map (Rat.castHom ℂ) = (ad D.L ℚ z).map (Rat.castHom ℂ) * X) :
    X ∈ Submodule.span ℂ (InvariantKernel.matrixInProof_8 '' W.TrdegOverCondition_2 D) := by
  classical
  let b := Basis.ofVectorSpace ℚ ℂ
  let XaImpl : Basis.ofVectorSpaceIndex ℚ ℂ → FlipCondition D.n ℚ := fun α => Matrix.of fun i j => b.repr (X i j) α
  let S := Finset.univ.biUnion (fun p : Fin D.n × Fin D.n => (b.repr (X p.1 p.2)).support)
  have hS : ∀ i j, (b.repr (X i j)).support ⊆ S := fun i j =>
    Finset.subset_biUnion_of_mem (fun p : Fin D.n × Fin D.n => (b.repr (X p.1 p.2)).support) (Finset.mem_univ (i, j))
  have hXe : X = ∑ α ∈ S, b α • InvariantKernel.matrixInProof_8 (XaImpl α) := by
    ext i j
    rw [Matrix.sum_apply]
    conv_lhs => rw [← b.linearCombination_repr (X i j)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (hS i j)]
    · refine Finset.sum_congr rfl fun α _ => ?_
      simp only [Matrix.smul_apply, InvariantKernel.matrixInProof_8, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, XaImpl, Rat.smul_def]
      ring
    · intro α _
      exact zero_smul _ _
  rw [hXe]
  refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨XaImpl α, ?_, rfl⟩)
  intro z
  ext i j
  have h1 := congrArg (fun M : FlipCondition D.n ℂ => b.repr (M i j) α) (hX z)
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at h1
  simp only [Matrix.mul_apply, Matrix.of_apply, XaImpl]
  have r1 : ∀ (q : ℚ) (w : ℂ), b.repr (w * Rat.castHom ℂ q) α = q * b.repr w α := fun q w => by
    rw [Rat.coe_castHom, mul_comm, ← Rat.smul_def, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  have r2 : ∀ (q : ℚ) (w : ℂ), b.repr (Rat.castHom ℂ q * w) α = q * b.repr w α := fun q w => by
    rw [Rat.coe_castHom, ← Rat.smul_def, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  simp only [r1, r2] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _
end

section
variable {D : Dt}
local notation "𝕍" => FullConditionCarrier D.L
local notation "𝕛" => toFunInvFun_33 D.L
local notation "𝔽" => algebraicClosure ℚ ℂ

theorem submoduleMembership_142 {I : LieIdeal ℂ 𝕍} (hI : I ∈ lieIdeal D) : linearMapToMatrix_3 I ∈ Submodule.span ℂ (InvariantKernel.matrixInProof_8 '' W.TrdegOverCondition_2 D) := by
  apply xMemSubmodule_19
  intro z
  rw [matrixSumApplyGt]
  exact (subgroupCondition_9 hI).2.1 _

theorem addMulVecAddSmul {I : LieIdeal ℂ 𝕍} {X Y : FlipCondition D.n ℂ} {c d : ℂ} (h : SubmoduleComapCondition I X c) (h' : SubmoduleComapCondition I Y d) :
    SubmoduleComapCondition I (X + Y) (c + d) := fun x hx => by rw [add_mulVec, h x hx, h' x hx, add_smul]

theorem smulMulVecSmulSmul {I : LieIdeal ℂ 𝕍} {X : FlipCondition D.n ℂ} {c : ℂ} (a : ℂ) (h : SubmoduleComapCondition I X c) :
    SubmoduleComapCondition I (a • X) (a * c) := fun x hx => by rw [smul_mulVec, h x hx, smul_smul]

theorem mulVecMulVecMulVecSmul_2 {I : LieIdeal ℂ 𝕍} {X Y : FlipCondition D.n ℂ} {c d : ℂ} (h : SubmoduleComapCondition I X c) (h' : SubmoduleComapCondition I Y d) :
    SubmoduleComapCondition I (X * Y) (c * d) := fun x hx => by
  rw [← mulVec_mulVec, h' x hx, mulVec_smul, h x hx, smul_smul, mul_comm]

theorem oneMulVecOneSmul (I : LieIdeal ℂ 𝕍) : SubmoduleComapCondition I 1 1 := fun x _ => by rw [one_mulVec, one_smul]

theorem zeroMulVecZeroSmul (I : LieIdeal ℂ 𝕍) : SubmoduleComapCondition I 0 0 := fun x _ => by rw [zero_mulVec, zero_smul]

theorem fullCondition_41 {I : LieIdeal ℂ 𝕍} {X : FlipCondition D.n ℂ} {c c' : ℂ} (h : SubmoduleComapCondition I X c) (e : c = c') : SubmoduleComapCondition I X c' :=
  e ▸ h

theorem xNeZero_7 {I : LieIdeal ℂ 𝕍} (hI : I ∈ lieIdeal D) : ∃ x ∈ submoduleComapInProof I, x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot fun h => hI.1 (submoduleComapIffBot.1 h)

theorem cIdentity_51 {I : LieIdeal ℂ 𝕍} {X : FlipCondition D.n ℂ} {c c' : ℂ} (hI : I ∈ lieIdeal D) (h : SubmoduleComapCondition I X c)
    (h' : SubmoduleComapCondition I X c') : c = c' := by
  obtain ⟨x, hx, x0⟩ := xNeZero_7 hI
  exact smul_left_injective ℂ x0 ((h x hx).symm.trans (h' x hx))

theorem polynomialIdentity_119 {A : FlipCondition D.n ℂ} {x : MatrixMvPolynomialCondition D.n ℂ} {c : ℂ} (h : A *ᵥ x = c • x) (p : Polynomial ℚ) :
    Polynomial.aeval A p *ᵥ x = Polynomial.aeval c p • x := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a hk => ?_)
  · rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec,
      algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, hp, hq, add_smul]
  · have e1 : Polynomial.C a * Polynomial.X ^ (k + 1) = (Polynomial.C a * Polynomial.X ^ k) * Polynomial.X := by
      rw [pow_succ, mul_assoc]
    rw [e1, map_mul (Polynomial.aeval A), map_mul (Polynomial.aeval c), Polynomial.aeval_X, Polynomial.aeval_X,
      ← mulVec_mulVec, h, mulVec_smul, hk, smul_smul, mul_comm]

theorem isAlgebraicInProof_88 {ω : FlipCondition D.n ℚ} {I : LieIdeal ℂ 𝕍} (hI : I ∈ lieIdeal D) {c : ℂ} (h : SubmoduleComapCondition I (InvariantKernel.matrixInProof_8 ω) c) :
    IsAlgebraic ℚ c := by
  obtain ⟨x, hx, x0⟩ := xNeZero_7 hI
  have hcp : Polynomial.aeval (InvariantKernel.matrixInProof_8 ω) ω.charpoly = 0 := by
    have e : InvariantKernel.matrixInProof_8 ω = (Algebra.ofId ℚ ℂ).mapMatrix ω := rfl
    rw [e, Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
  refine ⟨ω.charpoly, (Matrix.charpoly_monic ω).ne_zero, ?_⟩
  have := polynomialIdentity_119 (h x hx) ω.charpoly
  rw [hcp, zero_mulVec] at this
  exact (smul_eq_zero.1 this.symm).resolve_right x0

def FullConditionCondition_5 (X : FlipCondition D.n ℂ) : Prop := ∀ i j, X i j ∈ 𝔽

theorem matrixMulApply_15 {X Y : FlipCondition D.n ℂ} (hX : FullConditionCondition_5 X) (hY : FullConditionCondition_5 Y) : FullConditionCondition_5 (X * Y) := fun i j => by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hX i k) (hY k j)

theorem matrixAddApply_5 {X Y : FlipCondition D.n ℂ} (hX : FullConditionCondition_5 X) (hY : FullConditionCondition_5 Y) : FullConditionCondition_5 (X + Y) := fun i j => by
  rw [Matrix.add_apply]
  exact add_mem (hX i j) (hY i j)

theorem matrixSmulApply_8 {X : FlipCondition D.n ℂ} {c : ℂ} (hc : c ∈ 𝔽) (hX : FullConditionCondition_5 X) : FullConditionCondition_5 (c • X) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_mem hc (hX i j)

theorem oneApplyOneMem : FullConditionCondition_5 (1 : FlipCondition D.n ℂ) := fun i j => by
  rw [one_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem matrixInProof_927 (ω : FlipCondition D.n ℚ) : FullConditionCondition_5 (InvariantKernel.matrixInProof_8 ω) := fun i j => by
  show ((ω i j : ℚ) : ℂ) ∈ 𝔽
  rw [← eq_ratCast (algebraMap ℚ ℂ)]
  exact (algebraicClosure ℚ ℂ).algebraMap_mem _

theorem matrixNeD {I J : LieIdeal ℂ 𝕍} (hI : I ∈ lieIdeal D) (hJImpl : J ∈ lieIdeal D) (h : I ≠ J) :
    ∃ ω ∈ W.TrdegOverCondition_2 D, ∃ c d, SubmoduleComapCondition I (InvariantKernel.matrixInProof_8 ω) c ∧ SubmoduleComapCondition J (InvariantKernel.matrixInProof_8 ω) d ∧ c ≠ d := by
  by_contra hcon
  push Not at hcon
  have key : ∀ X ∈ Submodule.span ℂ (InvariantKernel.matrixInProof_8 '' W.TrdegOverCondition_2 D), ∃ c, SubmoduleComapCondition I X c ∧ SubmoduleComapCondition J X c := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ω, hω, rfl⟩ := hx
      obtain ⟨c, hc⟩ := existsLinearEquivSymmApplyApply (matrixIdentity_1045 hω) hI
      obtain ⟨d, hd⟩ := existsLinearEquivSymmApplyApply (matrixIdentity_1045 hω) hJImpl
      exact ⟨c, hc, fullCondition_41 hd (hcon ω hω c d hc hd).symm⟩
    | zero => exact ⟨0, zeroMulVecZeroSmul I, zeroMulVecZeroSmul J⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, h1, h2⟩ := hx
      obtain ⟨d, h3, h4⟩ := hy
      exact ⟨c + d, addMulVecAddSmul h1 h3, addMulVecAddSmul h2 h4⟩
    | smul a x _ hx =>
      obtain ⟨c, h1, h2⟩ := hx
      exact ⟨a * c, smulMulVecSmulSmul a h1, smulMulVecSmulSmul a h2⟩
  obtain ⟨c, h1, h2⟩ := key _ (submoduleMembership_142 hI)
  have e1 := cIdentity_51 hI h1 (linearEquivSymmApplyApply I)
  have e2 := cIdentity_51 hJImpl h2 (mapZeroZeroSmul hI hJImpl (Ne.symm h))
  exact one_ne_zero (e1.symm.trans e2)

theorem existsProd {K : LieIdeal ℂ 𝕍} (l : List (FlipCondition D.n ℂ)) (h : ∀ X ∈ l, ∃ c, SubmoduleComapCondition K X c) :
    ∃ c, SubmoduleComapCondition K l.prod c := by
  induction l with
  | nil => exact ⟨1, oneMulVecOneSmul K⟩
  | cons X l ih =>
    obtain ⟨c, hc⟩ := h X (List.mem_cons_self ..)
    obtain ⟨d, hd⟩ := ih fun Y hY => h Y (List.mem_cons_of_mem _ hY)
    rw [List.prod_cons]
    exact ⟨c * d, mulVecMulVecMulVecSmul_2 hc hd⟩

theorem prodInProof_9 {K : LieIdeal ℂ 𝕍} (l : List (FlipCondition D.n ℂ)) (h : ∀ X ∈ l, SubmoduleComapCondition K X 1) : SubmoduleComapCondition K l.prod 1 := by
  induction l with
  | nil => exact oneMulVecOneSmul K
  | cons X l ih =>
    rw [List.prod_cons]
    exact fullCondition_41 (mulVecMulVecMulVecSmul_2 (h X (List.mem_cons_self ..)) (ih fun Y hY => h Y (List.mem_cons_of_mem _ hY)))
      (mul_one 1)

theorem prodInProof_6 {K : LieIdeal ℂ 𝕍} (l : List (FlipCondition D.n ℂ)) (h : ∀ X ∈ l, ∃ c, SubmoduleComapCondition K X c)
    (h0 : ∃ X ∈ l, SubmoduleComapCondition K X 0) : SubmoduleComapCondition K l.prod 0 := by
  induction l with
  | nil =>
    obtain ⟨X, hX, -⟩ := h0
    simp at hX
  | cons X l ih =>
    rw [List.prod_cons]
    obtain ⟨Y, hY, hY0Impl⟩ := h0
    rcases List.mem_cons.1 hY with rfl | hY'
    · obtain ⟨d, hd⟩ := existsProd l fun Z hZImpl => h Z (List.mem_cons_of_mem _ hZImpl)
      exact fullCondition_41 (mulVecMulVecMulVecSmul_2 hY0Impl hd) (zero_mul d)
    · obtain ⟨c, hc⟩ := h X (List.mem_cons_self ..)
      exact fullCondition_41 (mulVecMulVecMulVecSmul_2 hc (ih (fun Z hZImpl => h Z (List.mem_cons_of_mem _ hZImpl)) ⟨Y, hY', hY0Impl⟩)) (mul_zero c)

theorem prodInProof_11 (l : List (FlipCondition D.n ℂ)) (h : ∀ X ∈ l, FullConditionCondition_5 X) : FullConditionCondition_5 l.prod := by
  induction l with
  | nil => exact oneApplyOneMem
  | cons X l ih =>
    rw [List.prod_cons]
    exact matrixMulApply_15 (h X (List.mem_cons_self ..)) (ih fun Y hY => h Y (List.mem_cons_of_mem _ hY))

theorem isAlgebraicInProof_135 {I : LieIdeal ℂ 𝕍} (hI : I ∈ lieIdeal D) : ∀ i j, IsAlgebraic ℚ (linearMapToMatrix_3 I i j) := by
  classical
  have ex : ∀ J : LieIdeal ℂ 𝕍, ∃ e : FlipCondition D.n ℂ, J ∈ lieIdeal D → J ≠ I →
      SubmoduleComapCondition I e 1 ∧ SubmoduleComapCondition J e 0 ∧ (∀ K ∈ lieIdeal D, ∃ c, SubmoduleComapCondition K e c) ∧ FullConditionCondition_5 e := by
    intro J
    by_cases hJImpl : J ∈ lieIdeal D ∧ J ≠ I
    · obtain ⟨ω, hω, c, d, hc, hd, hcd⟩ := matrixNeD hI hJImpl.1 (Ne.symm hJImpl.2)
      have cd : c - d ≠ 0 := sub_ne_zero.2 hcd
      have mk : ∀ K, ∀ c', SubmoduleComapCondition K (InvariantKernel.matrixInProof_8 ω) c' →
          SubmoduleComapCondition K ((c - d)⁻¹ • (InvariantKernel.matrixInProof_8 ω + (-d) • 1)) ((c - d)⁻¹ * (c' + -d * 1)) :=
        fun K c' h' => smulMulVecSmulSmul _ (addMulVecAddSmul h' (smulMulVecSmulSmul (-d) (oneMulVecOneSmul K)))
      refine ⟨(c - d)⁻¹ • (InvariantKernel.matrixInProof_8 ω + (-d) • 1), fun _ _ => ⟨?_, ?_, ?_, ?_⟩⟩
      · exact fullCondition_41 (mk I c hc) (by rw [mul_one, ← sub_eq_add_neg, inv_mul_cancel₀ cd])
      · exact fullCondition_41 (mk J d hd) (by rw [mul_one, add_neg_cancel, mul_zero])
      · intro K hK
        obtain ⟨c', hc'⟩ := existsLinearEquivSymmApplyApply (matrixIdentity_1045 hω) hK
        exact ⟨_, mk K c' hc'⟩
      · have ac : c ∈ 𝔽 := mem_algebraicClosure_iff.2 (isAlgebraicInProof_88 hI hc)
        have addLtR : d ∈ 𝔽 := mem_algebraicClosure_iff.2 (isAlgebraicInProof_88 hJImpl.1 hd)
        exact matrixSmulApply_8 (inv_mem (sub_mem ac addLtR)) (matrixAddApply_5 (matrixInProof_927 ω) (matrixSmulApply_8 (neg_mem addLtR) oneApplyOneMem))
    · exact ⟨1, fun h1 h2 => absurd ⟨h1, h2⟩ hJImpl⟩
  choose e he using ex
  have adjoinMembership_4 : ∀ X ∈ ((lieIdeal_2 D).toFinset.erase I).toList.map e, ∃ J, J ∈ lieIdeal D ∧ J ≠ I ∧ e J = X := by
    intro X hX
    obtain ⟨J, hJImpl, rfl⟩ := List.mem_map.1 hX
    rw [Finset.mem_toList, Finset.mem_erase] at hJImpl
    exact ⟨J, (lieIdeal_2 D).mem_toFinset.1 hJImpl.2, hJImpl.1, rfl⟩
  have hP : linearMapToMatrix_3 I = (((lieIdeal_2 D).toFinset.erase I).toList.map e).prod := by
    apply xEqY_77
    intro K hK x hx
    by_cases hKI : K = I
    · subst hKI
      rw [linearEquivSymmApplyApply K x hx]
      refine ((prodInProof_9 _ fun X hX => ?_) x hx).symm
      obtain ⟨J, hJImpl, hJI, rfl⟩ := adjoinMembership_4 X hX
      exact (he J hJImpl hJI).1
    · rw [mapZeroZeroSmul hI hK hKI x hx]
      refine ((prodInProof_6 _ (fun X hX => ?_) ⟨e K, ?_, (he K hK hKI).2.1⟩) x hx).symm
      · obtain ⟨J, hJImpl, hJI, rfl⟩ := adjoinMembership_4 X hX
        exact (he J hJImpl hJI).2.2.1 K hK
      · refine List.mem_map_of_mem ?_
        rw [Finset.mem_toList, Finset.mem_erase]
        exact ⟨hKI, (lieIdeal_2 D).mem_toFinset.2 hK⟩
  have hF : FullConditionCondition_5 (linearMapToMatrix_3 I) := by
    rw [hP]
    refine prodInProof_11 _ fun X hX => ?_
    obtain ⟨J, hJImpl, hJI, rfl⟩ := adjoinMembership_4 X hX
    exact (he J hJImpl hJI).2.2.2
  exact fun i j => mem_algebraicClosure_iff.1 (hF i j)
end

theorem mulIdentityLieIdeal : CenLieCondition := by
  intro D
  refine ⟨fun 𝔱 δ hc hδ hf ω hω => mulIdentity_1047 D 𝔱 δ hc hδ hf ω hω, (lieIdeal_2 D).toFinset.image linearMapToMatrix_3, ?_, ?_, ?_, ?_⟩
  · intro ε
    rw [Finset.mem_image]
    constructor
    · rintro ⟨I, hI, rfl⟩
      exact subgroupCondition_9 ((lieIdeal_2 D).mem_toFinset.1 hI)
    · intro h
      obtain ⟨I, hI, rfl⟩ := existsLieIdeal h
      exact ⟨I, (lieIdeal_2 D).mem_toFinset.2 hI, rfl⟩
  · rw [Finset.sum_image fun I _ J _ h => iEqJ_30 h]
    exact lieIdealEqOne
  · apply le_antisymm
    · rw [Submodule.span_le]
      intro ε hε
      rw [Finset.coe_image] at hε
      obtain ⟨I, hI, rfl⟩ := hε
      exact submoduleMembership_142 ((lieIdeal_2 D).mem_toFinset.1 hI)
    · rw [Submodule.span_le]
      rintro _ ⟨ω, hω, rfl⟩
      exact matrixMemSubmodule_7 hω
  · intro ε hε
    rw [Finset.mem_image] at hε
    obtain ⟨I, hI, rfl⟩ := hε
    refine ⟨isAlgebraicInProof_135 ((lieIdeal_2 D).mem_toFinset.1 hI), fun ε' hε' hNeInProof => ?_⟩
    rw [Finset.mem_image] at hε'
    obtain ⟨J, hJImpl, rfl⟩ := hε'
    exact mulEqZero_75 ((lieIdeal_2 D).mem_toFinset.1 hI) ((lieIdeal_2 D).mem_toFinset.1 hJImpl) fun h => hNeInProof (h ▸ rfl)

end PureShimura.GaloisRepresentations
