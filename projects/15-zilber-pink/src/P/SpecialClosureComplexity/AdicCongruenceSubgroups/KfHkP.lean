import Mathlib
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.FactorizationGeneralLinearGroup

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix
open E (snocLast)

section kfInProof_4
variable {n n₁ : ℕ}

theorem singleCast_2 (L : LieLattice n) (R : Type) [CommRing R] (i : Fin n) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  simp [ad, Pi.single_apply]

theorem iffCenCast (L : LieLattice n) {R : Type} [Field R] {T : FlipCondition n R} :
    T ∈ cenImpl L R ↔ ∀ i, T * (L.c i).map (Int.cast : ℤ → R) = (L.c i).map (Int.cast : ℤ → R) * T := by
  constructor
  · intro h i
    have h' : ∀ x, T * ad L R x = ad L R x * T := h
    have := h' (Pi.single i 1)
    rwa [singleCast_2] at this
  · intro h
    show ∀ x, T * ad L R x = ad L R x * T
    intro x
    simp only [ad, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]

theorem mulIdentity_1500 (L : LieLattice n) {R : Type} [Field R] {T : FlipCondition n R} (hT : T ∈ cenImpl L R) (x : MatrixMvPolynomialCondition n R) :
    ad L R (T *ᵥ x) = T * ad L R x := by
  have hT' : ∀ y, T * ad L R y = ad L R y * T := hT
  refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
  simp only [Matrix.toLin'_apply]
  calc ad L R (T *ᵥ x) *ᵥ y = -(ad L R y *ᵥ (T *ᵥ x)) := PureShimura.L.mulVecDotProductEq _ _
    _ = -((ad L R y * T) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = -((T * ad L R y) *ᵥ x) := by rw [hT' y]
    _ = -(T *ᵥ (ad L R y *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
    _ = -(T *ᵥ (-(ad L R x *ᵥ y))) := by rw [PureShimura.L.mulVecDotProductEq y x]
    _ = (T * ad L R x) *ᵥ y := by rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]

theorem mulIdentity_1261 {L : LieLattice n} {J₀ : MatrixMvPolynomialCondition n ℝ} (h : J₀ ∈ pts L) {R : Type} [Field R] [CharZero R]
    {T S : FlipCondition n R} (hT : T ∈ cenImpl L R) (hS : S ∈ cenImpl L R) : T * S = S * T := by
  have hT' : ∀ y, T * ad L R y = ad L R y * T := hT
  have hS' : ∀ y, S * ad L R y = ad L R y * S := hS
  have hT'' : ∀ y M, T * (ad L R y * M) = ad L R y * (T * M) := fun y M => by rw [← mul_assoc, hT', mul_assoc]
  have hS'' : ∀ y M, S * (ad L R y * M) = ad L R y * (S * M) := fun y M => by rw [← mul_assoc, hS', mul_assoc]
  have hD : T * S - S * T ∈ cenImpl L R := by
    show ∀ y, (T * S - S * T) * ad L R y = ad L R y * (T * S - S * T)
    intro y
    simp only [sub_mul, mul_sub, mul_assoc, hS', hT', hT'', hS'']
  have h0 : ∀ x, (T * S - S * T) *ᵥ x = 0 := fun x => PureShimura.L.xEqZero_2 h (by
    rw [mulIdentity_1500 L hD, sub_mul, mul_assoc, hS' x, ← mul_assoc, ← mulIdentity_1500 L hT, mul_assoc, ← mulIdentity_1500 L hT, hS',
      sub_self])
  exact sub_eq_zero.1 (Matrix.toLin'.injective (LinearMap.ext fun x => by
    rw [Matrix.toLin'_apply, h0 x, map_zero, LinearMap.zero_apply]))

theorem mulIdentity_1015 {a b c : Type} [Fintype b] (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) (B : Matrix b c ℂ) :
    (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul (f := (σ : ℂ →+* ℂ))

theorem aIdentity_193 {a b : Type} (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) : (A.map σ.symm).map σ = A := by
  ext i j; simp

theorem kfEq_3 {a b : Type} (σ : ℂ ≃+* ℂ) (z : ℂ) (A : Matrix a b ℂ) : (z • A).map σ = σ z • A.map σ := by
  ext i j; simp

theorem matrixSumApplyGt_2 (L : LieLattice n) (σ : ℂ ≃+* ℂ) (x : MatrixMvPolynomialCondition n ℂ) :
    (ad L ℂ x).map σ = ad L ℂ (fun i => σ (x i)) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem kfEq {a b : Type} (σ : ℂ ≃+* ℂ) (A : Matrix a b ℤ) : (idealEqTop ℂ A).map σ = idealEqTop ℂ A := by
  ext i j; simp [idealEqTop]

theorem cenMembership_3 (L : LieLattice n) (σ : ℂ ≃+* ℂ) {T : FlipCondition n ℂ} (hT : T ∈ cenImpl L ℂ) : T.map σ ∈ cenImpl L ℂ := by
  have hT' : ∀ y, T * ad L ℂ y = ad L ℂ y * T := hT
  show ∀ x, T.map σ * ad L ℂ x = ad L ℂ x * T.map σ
  intro x
  have e : ad L ℂ x = (ad L ℂ (fun i => σ.symm (x i))).map σ := by rw [matrixSumApplyGt_2]; simp
  rw [e, ← mulIdentity_1015, ← mulIdentity_1015, hT']

structure MatrixCenKfData (L : LieLattice n) (L₁ : LieLattice n₁) (J : Matrix (Fin n₁) (Fin n) ℂ) (J' : Matrix (Fin n) (Fin n₁) ℂ)
    (ε : FlipCondition n ℂ) : Prop where
  a : J' * J = ε
  b : J * ε = J
  c : ε * J' = J'
  d : J * J' ∈ cenImpl L₁ ℂ
  e : ∀ ω ∈ cenImpl L₁ ℂ, ∃ z : ℂ, ω * J = z • J
  f : ∀ x, ad L₁ ℂ (J *ᵥ x) = J * ad L ℂ x * J'
  g : ε ∈ cenImpl L ℂ

variable {L : LieLattice n} {L₁ : LieLattice n₁} {J : Matrix (Fin n₁) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin n₁) ℂ} {ε : FlipCondition n ℂ}

theorem MatrixCenKfData.mapDomainEqDegree (h : MatrixCenKfData L L₁ J J' ε) (σ : ℂ ≃+* ℂ) : MatrixCenKfData L L₁ (J.map σ) (J'.map σ) (ε.map σ) where
  a := by rw [← mulIdentity_1015, h.a]
  b := by rw [← mulIdentity_1015, h.b]
  c := by rw [← mulIdentity_1015, h.c]
  d := by rw [← mulIdentity_1015]; exact cenMembership_3 L₁ σ h.d
  e ω hω := by
    obtain ⟨z, hz⟩ := h.e (ω.map σ.symm) (cenMembership_3 L₁ σ.symm hω)
    refine ⟨σ z, ?_⟩
    have h1 := congrArg (fun M => M.map σ) hz
    simp only [mulIdentity_1015, aIdentity_193, kfEq_3] at h1
    exact h1
  f x := by
    have h1 := congrArg (fun M => M.map σ) (h.f (fun i => σ.symm (x i)))
    simp only [mulIdentity_1015, matrixSumApplyGt_2] at h1
    have e1 : (fun i => σ ((J *ᵥ fun i => σ.symm (x i)) i)) = J.map σ *ᵥ x := by
      ext i; simp [Matrix.mulVec, dotProduct, map_sum]
    have e2 : (fun i => σ (σ.symm (x i))) = x := by ext i; simp
    rw [e1, e2] at h1
    exact h1
  g := cenMembership_3 L σ h.g

theorem MatrixCenKfData.mulIdentity_888 (h : MatrixCenKfData L L₁ J J' ε) : J' * (J * J') = J' := by rw [← Matrix.mul_assoc, h.a, h.c]

theorem MatrixCenKfData.mulEqJ (h : MatrixCenKfData L L₁ J J' ε) : J * J' * J = J := by rw [Matrix.mul_assoc, h.a, h.b]

theorem MatrixCenKfData.eeImpl (h : MatrixCenKfData L L₁ J J' ε) : ε * ε = ε := by
  calc ε * ε = (J' * J) * ε := by rw [h.a]
    _ = J' * (J * ε) := Matrix.mul_assoc _ _ _
    _ = ε := by rw [h.b, h.a]

theorem MatrixCenKfData.e' (h : MatrixCenKfData L L₁ J J' ε) {y₁ : MatrixMvPolynomialCondition n₁ ℝ} (hL₁ : y₁ ∈ pts L₁) {ω : FlipCondition n₁ ℂ} (hω : ω ∈ cenImpl L₁ ℂ) {z : ℂ}
    (hz : ω * J = z • J) : J' * ω = z • J' := by
  calc J' * ω = (J' * (J * J')) * ω := by rw [h.mulIdentity_888]
    _ = J' * (ω * (J * J')) := by rw [Matrix.mul_assoc, mulIdentity_1261 hL₁ h.d hω]
    _ = J' * ((ω * J) * J') := by rw [Matrix.mul_assoc ω]
    _ = z • (J' * (J * J')) := by rw [hz, Matrix.smul_mul, Matrix.mul_smul]
    _ = z • J' := by rw [h.mulIdentity_888]
end kfInProof_4

section kfInProof_3
variable {n n₁ : ℕ}

theorem matrixSumApplyGt_4 (L : LieLattice n) {K : Type} [Field K] (κ : K →+* ℂ) (x : MatrixMvPolynomialCondition n K) :
    (ad L K x).map κ = ad L ℂ (fun i => κ (x i)) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem cenMembership_2 (L : LieLattice n) {K : Type} [Field K] (κ : K →+* ℂ) {T : FlipCondition n K} (hT : T ∈ cenImpl L K) :
    T.map κ ∈ cenImpl L ℂ := by
  rw [iffCenCast] at hT ⊢
  intro i
  have h1 := congrArg (fun M => M.map κ) (hT i)
  simp only [Matrix.map_mul (f := κ)] at h1
  have e : ((L.c i).map (Int.cast : ℤ → K)).map κ = (L.c i).map (Int.cast : ℤ → ℂ) := by ext; simp
  rw [e] at h1
  exact h1

theorem mulIdentity_913 (L : LieLattice n) {T : FlipCondition n ℂ} (hT : T ∈ cenImpl L ℂ) {M : FlipCondition n ℂ}
    (hM : ∀ ω : FlipCondition n ℚ, ω ∈ cenImpl L ℚ → M * ω.map (Rat.cast : ℚ → ℂ) = ω.map (Rat.cast : ℚ → ℂ) * M) : M * T = T * M := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℂ
  let f : Module.Basis.ofVectorSpaceIndex ℚ ℂ → FlipCondition n ℚ := fun b => T.map (fun z => B.repr z b)
  have key : ∀ b (z : ℂ) (m : ℤ), B.repr (z * (m : ℂ)) b = B.repr z b * m := fun b z m => by
    have : z * (m : ℂ) = ((m : ℚ)) • z := by rw [Rat.smul_def]; push_cast; ring
    rw [this, map_smul]; simp [mul_comm]
  have keyImpl : ∀ b (z : ℂ) (m : ℤ), B.repr ((m : ℂ) * z) b = m * B.repr z b := fun b z m => by
    rw [mul_comm, key, mul_comm]
  have hf : ∀ b, f b ∈ cenImpl L ℚ := fun b => by
    rw [iffCenCast] at hT ⊢
    intro i
    ext p q
    have h1 := congrArg (fun M : FlipCondition n ℂ => B.repr (M p q) b) (hT i)
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, key, keyImpl] at h1
    simpa [f, Matrix.mul_apply] using h1
  let S : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℂ) := Finset.univ.biUnion fun p : Fin n × Fin n => (B.repr (T p.1 p.2)).support
  have hT' : T = ∑ b ∈ S, (B b : ℂ) • (f b).map (Rat.cast : ℚ → ℂ) := by
    ext p q
    have hsub : (B.repr (T p q)).support ⊆ S := fun b hb => Finset.mem_biUnion.2 ⟨(p, q), Finset.mem_univ _, hb⟩
    have h1 := B.linearCombination_repr (T p q)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub (fun i a => a • B i) (fun _ _ => zero_smul _ _)] at h1
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, f]
    conv_lhs => rw [← h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Rat.smul_def, mul_comm]
  rw [hT', Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hM _ (hf b)]

theorem cenMembership {D : Dt} {O : FlipCondition D.n ℤ} (h : E.TrdegOverCondition_2 D ⊤ O) (R : Type) [Field R] : idealEqTop R O ∈ cenImpl D.L R := by
  have hZImpl : ∀ i, O * D.L.c i = D.L.c i * O := fun i => by
    ext p j
    have e0 : (D.L.c i).map (Int.cast : ℤ → ℤ) = D.L.c i := by ext; simp
    have h1 := (h (Pi.single i 1) Submodule.mem_top).2 (Pi.single j 1) Submodule.mem_top
    rw [singleCast_2, e0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one] at h1
    have h2 := congrFun h1 p
    simpa [Matrix.col_apply, Matrix.transpose_apply] using h2
  rw [iffCenCast]
  intro i
  have e : (O * D.L.c i).map (Int.castRingHom R) = (D.L.c i * O).map (Int.castRingHom R) := by rw [hZImpl i]
  rw [Matrix.map_mul, Matrix.map_mul] at e
  exact e

theorem mulIdentity_1025 {a b c : Type} [Fintype b] (R : Type) [CommRing R] (A : Matrix a b ℤ) (B : Matrix b c ℤ) :
    idealEqTop R (A * B) = idealEqTop R A * idealEqTop R B := Matrix.map_mul (f := Int.castRingHom R)

theorem mulIdentity_1362 (P O K' : FlipCondition n₁ ℂ) (ι' mulIdentityFlipCondition_2 : Matrix (Fin n₁) (Fin n) ℂ) (k : FlipCondition n ℂ) (X : Matrix (Fin n) (Fin n₁) ℂ)
    (z : ℂ) (hMulIdentity_11 : P * O = O * P) (hMulIdentity_214 : P * ι' = mulIdentityFlipCondition_2) (hz : O * mulIdentityFlipCondition_2 = z • mulIdentityFlipCondition_2) (hK : K' * mulIdentityFlipCondition_2 = mulIdentityFlipCondition_2 * k) :
    P * (O * ι' * k * X) = K' * (P * (O * ι' * X)) := by
  calc P * (O * ι' * k * X) = (P * O) * ι' * k * X := by simp only [Matrix.mul_assoc]
    _ = O * (P * ι') * k * X := by rw [hMulIdentity_11]; simp only [Matrix.mul_assoc]
    _ = (O * mulIdentityFlipCondition_2) * k * X := by rw [hMulIdentity_214]
    _ = z • (mulIdentityFlipCondition_2 * k * X) := by rw [hz]; simp only [Matrix.smul_mul]
    _ = z • (K' * mulIdentityFlipCondition_2 * X) := by rw [hK]
    _ = K' * ((O * mulIdentityFlipCondition_2) * X) := by rw [hz]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    _ = K' * (O * (P * ι') * X) := by rw [hMulIdentity_214]
    _ = K' * (P * (O * ι' * X)) := by
        rw [show P * (O * ι' * X) = O * (P * ι') * X by
          rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P O, hMulIdentity_11]; simp only [Matrix.mul_assoc]]
end kfInProof_3

section kfInProof_5
variable {D D₁ : Dt} {F : snocLast} {ε : FlipCondition D.n ℂ} {q : ℕ} (b : Bc D D₁ F ε q)

theorem kfInProof (hε : ε ∈ cenImpl D.L ℂ) : MatrixCenKfData D.L D₁.L b.J b.J' ε :=
  ⟨b.jjImpl.1, b.jjImpl.2.1, b.jjImpl.2.2.1, b.jjImpl.2.2.2.2.1, b.jjImpl.2.2.2.2.2.1, b.jjImpl.2.2.2.2.2.2, hε⟩

theorem mulIdentity_891 (σ : ℂ ≃+* ℂ) : b.J.map σ * b.J'.map σ * idealEqTop ℂ b.ι = b.J.map σ := by
  have h1 := congrArg (fun M => M.map σ) b.jjImpl.2.2.2.1
  simp only [mulIdentity_1015, kfEq] at h1
  exact h1

theorem mulIdentity_1392 (hε : ε ∈ cenImpl D.L ℂ) (σ : ℂ ≃+* ℂ) : b.J'.map σ * idealEqTop ℂ b.ι = ε.map σ := by
  have h := (kfInProof b hε).mapDomainEqDegree σ
  calc b.J'.map σ * idealEqTop ℂ b.ι = (b.J'.map σ * (b.J.map σ * b.J'.map σ)) * idealEqTop ℂ b.ι := by rw [h.mulIdentity_888]
    _ = b.J'.map σ * (b.J.map σ * b.J'.map σ * idealEqTop ℂ b.ι) := by simp only [Matrix.mul_assoc]
    _ = ε.map σ := by rw [mulIdentity_891, h.a]

theorem sumEqOne_15 : ∑ i, idealEqTop ℂ (b.O i) * idealEqTop ℂ b.ι * idealEqTop ℂ (b.X i) = 1 := by
  have h1 := congrArg (fun M => M.map (Int.cast : ℤ → ℂ)) b.one.1
  ext p q
  have h2 := congrFun (congrFun h1 p) q
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, idealEqTop] at h2 ⊢
  push_cast at h2
  exact h2

theorem sumEqOne_14 (K : Type) [Field K] : ∑ i, idealEqTop K (b.O i * b.ι) * idealEqTop K (b.X i) = 1 := by
  have h1 := congrArg (fun M => M.map (Int.cast : ℤ → K)) b.one.1
  ext p q
  have h2 := congrFun (congrFun h1 p) q
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, idealEqTop] at h2 ⊢
  push_cast at h2 ⊢
  exact h2

theorem mulEqZero_70 (ρ : ℂ ≃+* ℂ) : ∃ τ₀ ∈ b.s, ValuationAlgebraMapCondition F ρ τ₀ ∧ (∀ t ∈ b.s, ValuationAlgebraMapCondition F ρ t → t = τ₀) ∧ b.J.map ρ = b.J.map τ₀ ∧
    b.J'.map ρ = b.J'.map τ₀ ∧ ∀ τ ∈ b.s, τ ≠ τ₀ → b.J'.map ρ * b.J.map τ = 0 := by
  obtain ⟨τ₀, ⟨h0s, hNormNonnegIdentity⟩, hu⟩ := (b.rat.2.2.2.2.1 ρ).2
  refine ⟨τ₀, h0s, hNormNonnegIdentity, fun t ht ha => hu t ⟨ht, ha⟩, ?_, ?_, ?_⟩
  · ext i j; exact hNormNonnegIdentity _ (b.rat.1 i j)
  · ext i j; exact hNormNonnegIdentity _ (b.rat.2.1 i j)
  · intro τ hτ hNeInProof
    have hna : ¬ ValuationAlgebraMapCondition F (τ.trans ρ.symm) (.refl ℂ) := fun hagImpl => hNeInProof (hu τ ⟨hτ, fun z hz => by
      have := hagImpl z hz
      simp only [RingEquiv.trans_apply, RingEquiv.refl_apply] at this
      rw [show ρ z = ρ (ρ.symm (τ z)) by rw [this], RingEquiv.apply_symm_apply]⟩)
    have h1 := congrArg (fun M => M.map ρ) ((b.rat.2.2.2.2.1 (τ.trans ρ.symm)).1 hna)
    simp only [mulIdentity_1015] at h1
    have e : (b.J.map (τ.trans ρ.symm)).map ρ = b.J.map τ := by ext; simp
    rw [e] at h1
    simpa using h1

theorem mulEqZero_78 {σ : ℂ ≃+* ℂ} (hσ : σ ∈ b.s) : ∀ τ ∈ b.s, τ ≠ σ → b.J'.map σ * b.J.map τ = 0 := by
  obtain ⟨τ₀, _, -, hu, -, -, ho⟩ := mulEqZero_70 b σ
  have e := hu σ hσ (fun _ _ => rfl)
  subst e
  exact ho
end kfInProof_5

section flipCondition_11
variable {D D₁ : Dt} {F : snocLast} {ε : FlipCondition D.n ℂ} {q : ℕ} (b : Bc D D₁ F ε q)

def flipCondition_11 (kf : (ℂ ≃+* ℂ) → FlipCondition D.n ℂ) : FlipCondition D₁.n ℂ := ∑ σ ∈ b.s, b.J.map σ * kf σ * b.J'.map σ

include b in
theorem matrixMulApply_20 : IntegralBoundLieCondition F ε := fun i j => by
  rw [← b.jjImpl.1, Matrix.mul_apply]
  exact IntermediateField.sum_mem _ fun r _ => IntermediateField.mul_mem _ (b.rat.2.1 i r) (b.rat.1 r j)

variable (hε : ε ∈ cenImpl D.L ℂ)
include hε

theorem ratMulIdentityGt (k : FlipCondition D.n ℂ) (hk : ∀ T ∈ cenImpl D.L ℂ, k * T = T * k) : b.ext ℂ k = flipCondition_11 b fun _ => k := by
  have hs : ∑ σ ∈ b.s, (b.J * b.J').map σ = 1 := b.rat.2.2.2.2.2
  have mapsToIdentity : ∀ σ ∈ b.s, (b.J * b.J').map σ * b.ext ℂ k = b.J.map σ * k * b.J'.map σ := by
    intro σ _
    have h := (kfInProof b hε).mapDomainEqDegree σ
    have hP : (b.J * b.J').map σ = b.J.map σ * b.J'.map σ := mulIdentity_1015 _ _ _
    have hK : b.J.map σ * k * b.J'.map σ * b.J.map σ = b.J.map σ * k := by
      rw [Matrix.mul_assoc (b.J.map σ * k), h.a, Matrix.mul_assoc, hk _ h.g, ← Matrix.mul_assoc, h.b]
    have hMulIdentity_214 := mulIdentity_891 b σ
    rw [hP]
    unfold Bc.ext
    rw [Matrix.mul_sum]
    have term : ∀ i, b.J.map σ * b.J'.map σ * (idealEqTop ℂ (b.O i * b.ι) * k * idealEqTop ℂ (b.X i)) =
        b.J.map σ * k * b.J'.map σ * (b.J.map σ * b.J'.map σ * (idealEqTop ℂ (b.O i) * idealEqTop ℂ b.ι * idealEqTop ℂ (b.X i))) := fun i => by
      obtain ⟨z, hz⟩ := h.e _ (cenMembership (b.one.2 i) ℂ)
      rw [mulIdentity_1025]
      exact mulIdentity_1362 _ _ _ _ _ k _ z (mulIdentity_1261 D₁.mem h.d (cenMembership (b.one.2 i) ℂ)) hMulIdentity_214 hz hK
    rw [Finset.sum_congr rfl fun i _ => term i, ← Matrix.mul_sum, ← Matrix.mul_sum, sumEqOne_15, Matrix.mul_one,
      ← Matrix.mul_assoc, hK]
  calc b.ext ℂ k = (∑ σ ∈ b.s, (b.J * b.J').map σ) * b.ext ℂ k := by rw [hs, Matrix.one_mul]
    _ = flipCondition_11 b (fun _ => k) := by rw [Matrix.sum_mul]; exact Finset.sum_congr rfl mapsToIdentity

variable (kf : (ℂ ≃+* ℂ) → FlipCondition D.n ℂ)

theorem mulIdentity_1004 {τ : ℂ ≃+* ℂ} (hτ : τ ∈ b.s) : flipCondition_11 b kf * b.J.map τ = b.J.map τ * kf τ * ε.map τ := by
  unfold flipCondition_11
  rw [Matrix.sum_mul, Finset.sum_eq_single τ]
  · rw [Matrix.mul_assoc (b.J.map τ * kf τ), ((kfInProof b hε).mapDomainEqDegree τ).a]
  · intro σ hσ hNeInProof
    rw [Matrix.mul_assoc (b.J.map σ * kf σ), mulEqZero_78 b hσ τ hτ (Ne.symm hNeInProof), Matrix.mul_zero]
  · intro h; exact absurd hτ h

theorem mulIdentity_1323 (hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ) (ρ : ℂ ≃+* ℂ) :
    ∃ τ₀ ∈ b.s, ValuationAlgebraMapCondition F ρ τ₀ ∧ b.J'.map ρ * flipCondition_11 b kf = kf τ₀ * b.J'.map ρ := by
  obtain ⟨τ₀, h0, ha, -, hJImpl, hJ', ho⟩ := mulEqZero_70 b ρ
  have h := (kfInProof b hε).mapDomainEqDegree τ₀
  have hInvAntiIdentity_2 : ε.map ρ = ε.map τ₀ := by ext i j; exact ha _ (matrixMulApply_20 b i j)
  refine ⟨τ₀, h0, ha, ?_⟩
  unfold flipCondition_11
  rw [Matrix.mul_sum, Finset.sum_eq_single τ₀]
  · rw [hJ', ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.a, ← hk _ h0, Matrix.mul_assoc, h.c]
  · intro σ hσ hNeInProof
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ho σ hσ hNeInProof, Matrix.zero_mul, Matrix.zero_mul]
  · intro h; exact absurd h0 h

theorem mulIdentity_1514 (hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ) {σ : ℂ ≃+* ℂ} (hσ : σ ∈ b.s) :
    b.J'.map σ * flipCondition_11 b kf = kf σ * b.J'.map σ := by
  obtain ⟨τ₀, h0, ha, e⟩ := mulIdentity_1323 b hε kf hk σ
  obtain ⟨t, -, -, hu, -⟩ := mulEqZero_70 b σ
  have e1 := hu σ hσ (fun _ _ => rfl)
  have e2 := hu τ₀ h0 ha
  rw [e, e2.trans e1.symm]

theorem mulIdentity_953 {T : FlipCondition D₁.n ℂ} (hT : T ∈ cenImpl D₁.L ℂ) : T * flipCondition_11 b kf = flipCondition_11 b kf * T := by
  unfold flipCondition_11
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h := (kfInProof b hε).mapDomainEqDegree σ
  obtain ⟨z, hz⟩ := h.e T hT
  have hz' := h.e' D₁.mem hT hz
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hz, Matrix.mul_assoc (b.J.map σ * kf σ) (b.J'.map σ) T, hz']
  simp only [Matrix.smul_mul, Matrix.mul_smul]

theorem kfIdentity (kf' : (ℂ ≃+* ℂ) → FlipCondition D.n ℂ) (hk' : ∀ σ ∈ b.s, kf' σ * ε.map σ = ε.map σ * kf' σ) :
    flipCondition_11 b kf * flipCondition_11 b kf' = flipCondition_11 b (fun σ => kf σ * kf' σ) := by
  calc flipCondition_11 b kf * flipCondition_11 b kf' = ∑ σ ∈ b.s, b.J.map σ * kf σ * b.J'.map σ * flipCondition_11 b kf' := Matrix.sum_mul _ _ _
    _ = ∑ σ ∈ b.s, b.J.map σ * kf σ * (b.J'.map σ * flipCondition_11 b kf') := by simp only [Matrix.mul_assoc]
    _ = ∑ σ ∈ b.s, b.J.map σ * kf σ * (kf' σ * b.J'.map σ) :=
        Finset.sum_congr rfl fun σ hσ => by rw [mulIdentity_1514 b hε kf' hk' hσ]
    _ = flipCondition_11 b (fun σ => kf σ * kf' σ) := by unfold flipCondition_11; simp only [Matrix.mul_assoc]

theorem mulIdentity_1165 (hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ)
    (hH : ∀ σ ∈ b.s, ∀ a, kf σ * ad D.L ℂ a = ad D.L ℂ (kf σ *ᵥ a) * kf σ) (y : MatrixMvPolynomialCondition D₁.n ℂ) :
    flipCondition_11 b kf * ad D₁.L ℂ y = ad D₁.L ℂ (flipCondition_11 b kf *ᵥ y) * flipCondition_11 b kf := by
  have hy : y = ∑ τ ∈ b.s, b.J.map τ *ᵥ (b.J'.map τ *ᵥ y) := by
    conv_lhs => rw [← Matrix.one_mulVec y, ← b.rat.2.2.2.2.2]
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [mulIdentity_1015, ← Matrix.mulVec_mulVec]
  have one : ∀ τ ∈ b.s, ∀ a, flipCondition_11 b kf * ad D₁.L ℂ (b.J.map τ *ᵥ a) =
      ad D₁.L ℂ (flipCondition_11 b kf *ᵥ (b.J.map τ *ᵥ a)) * flipCondition_11 b kf := by
    intro τ hτ a
    have h := (kfInProof b hε).mapDomainEqDegree τ
    have hvImpl : flipCondition_11 b kf *ᵥ (b.J.map τ *ᵥ a) = b.J.map τ *ᵥ (kf τ *ᵥ (ε.map τ *ᵥ a)) := by
      rw [Matrix.mulVec_mulVec, mulIdentity_1004 b hε kf hτ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hvImpl]
    calc flipCondition_11 b kf * ad D₁.L ℂ (b.J.map τ *ᵥ a) = b.J.map τ * kf τ * ε.map τ * ad D.L ℂ a * b.J'.map τ := by
          rw [h.f, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mulIdentity_1004 b hε kf hτ]
      _ = b.J.map τ * (kf τ * ad D.L ℂ (ε.map τ *ᵥ a)) * b.J'.map τ := by
          simp only [mulIdentity_1500 D.L h.g, Matrix.mul_assoc]
      _ = b.J.map τ * ad D.L ℂ (kf τ *ᵥ (ε.map τ *ᵥ a)) * (kf τ * b.J'.map τ) := by
          rw [hH τ hτ]; simp only [Matrix.mul_assoc]
      _ = b.J.map τ * ad D.L ℂ (kf τ *ᵥ (ε.map τ *ᵥ a)) * (b.J'.map τ * flipCondition_11 b kf) := by
          rw [mulIdentity_1514 b hε kf hk hτ]
      _ = ad D₁.L ℂ (b.J.map τ *ᵥ (kf τ *ᵥ (ε.map τ *ᵥ a))) * flipCondition_11 b kf := by
          simp only [h.f, Matrix.mul_assoc]
  rw [hy, PureShimura.L.sumIdentity_2, Matrix.mulVec_sum, PureShimura.L.sumIdentity_2, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun τ hτ => one τ hτ _

theorem mulIdentity_1274 (k : FlipCondition D.n ℂ) (hk : ∀ T ∈ cenImpl D.L ℂ, k * T = T * k) :
    flipCondition_11 b (fun _ => k) * idealEqTop ℂ b.ι = idealEqTop ℂ b.ι * k := by
  calc flipCondition_11 b (fun _ => k) * idealEqTop ℂ b.ι = ∑ σ ∈ b.s, b.J.map σ * k := by
        unfold flipCondition_11
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have h := (kfInProof b hε).mapDomainEqDegree σ
        rw [Matrix.mul_assoc (b.J.map σ * k), mulIdentity_1392 b hε, Matrix.mul_assoc, hk _ h.g, ← Matrix.mul_assoc, h.b]
    _ = (∑ σ ∈ b.s, (b.J * b.J').map σ) * idealEqTop ℂ b.ι * k := by
        rw [Matrix.sum_mul, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [mulIdentity_1015, mulIdentity_891]
    _ = idealEqTop ℂ b.ι * k := by rw [b.rat.2.2.2.2.2, Matrix.one_mul]
end flipCondition_11

section flipCondition_10
variable {n n₁ : ℕ} {L : LieLattice n} {L₁ : LieLattice n₁} {J : Matrix (Fin n₁) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin n₁) ℂ}
  {ε : FlipCondition n ℂ}

def flipCondition_10 (J : Matrix (Fin n₁) (Fin n) ℂ) (J' : Matrix (Fin n) (Fin n₁) ℂ) (ε : FlipCondition n ℂ) (k : FlipCondition n₁ ℂ) : FlipCondition n ℂ :=
  J' * k * J + (1 - ε)

theorem MatrixCenKfData.hJImpl (h : MatrixCenKfData L L₁ J J' ε) : J * (1 - ε) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, h.b, sub_self]
theorem MatrixCenKfData.mulEqZero_37 (h : MatrixCenKfData L L₁ J J' ε) : (1 - ε) * J' = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, h.c, sub_self]
theorem MatrixCenKfData.mulEqSub_13 (h : MatrixCenKfData L L₁ J J' ε) : (1 - ε) * (1 - ε) = 1 - ε := by
  rw [sub_mul, one_mul, mul_sub, mul_one, h.eeImpl, sub_self, sub_zero]
theorem MatrixCenKfData.mulEqZero_2 (h : MatrixCenKfData L L₁ J J' ε) : ε * (1 - ε) = 0 := by rw [mul_sub, mul_one, h.eeImpl, sub_self]
theorem MatrixCenKfData.hQc (h : MatrixCenKfData L L₁ J J' ε) : ∀ x, (1 - ε) * ad L ℂ x = ad L ℂ x * (1 - ε) := fun x => by
  rw [sub_mul, mul_sub, one_mul, mul_one, (h.g : ∀ x, ε * ad L ℂ x = ad L ℂ x * ε) x]

variable (h : MatrixCenKfData L L₁ J J' ε) {k : FlipCondition n₁ ℂ} (coreInProof : k * (J * J') = (J * J') * k)
include h

include coreInProof in
theorem mulIdentity_1186 : J' * k = flipCondition_10 J J' ε k * J' := by
  calc J' * k = J' * (J * J') * k := by rw [h.mulIdentity_888]
    _ = J' * (k * (J * J')) := by rw [coreInProof]; simp only [Matrix.mul_assoc]
    _ = flipCondition_10 J J' ε k * J' := by
        unfold flipCondition_10
        rw [Matrix.add_mul, h.mulEqZero_37, add_zero]
        simp only [Matrix.mul_assoc]

theorem mulEqSub_14 : flipCondition_10 J J' ε k * (1 - ε) = 1 - ε := by
  unfold flipCondition_10
  rw [add_mul, Matrix.mul_assoc (J' * k) J (1 - ε), h.hJImpl, Matrix.mul_zero, zero_add, h.mulEqSub_13]

include coreInProof in
theorem mulIdentity_1064 (k' : FlipCondition n₁ ℂ) : flipCondition_10 J J' ε k * flipCondition_10 J J' ε k' = flipCondition_10 J J' ε (k * k') := by
  unfold flipCondition_10
  have e1 : J' * k * J * (J' * k' * J) = J' * (k * k') * J := by
    calc J' * k * J * (J' * k' * J) = J' * (k * (J * J')) * k' * J := by simp only [Matrix.mul_assoc]
      _ = J' * (J * J') * k * k' * J := by rw [coreInProof]; simp only [Matrix.mul_assoc]
      _ = J' * (k * k') * J := by rw [h.mulIdentity_888]; simp only [Matrix.mul_assoc]
  have hz1Impl : J' * k * J * (1 - ε) = 0 := by rw [Matrix.mul_assoc (J' * k) J, h.hJImpl, Matrix.mul_zero]
  have hz2 : (1 - ε) * (J' * k' * J) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.mulEqZero_37, Matrix.zero_mul, Matrix.zero_mul]
  rw [add_mul, mul_add, mul_add, e1, hz1Impl, hz2, h.mulEqSub_13, add_zero, zero_add]

theorem oneIdentity_425 : flipCondition_10 J J' ε 1 = 1 := by
  unfold flipCondition_10
  rw [Matrix.mul_one, h.a, add_sub_cancel]

include coreInProof in
theorem mulIdentity_1288 (hH : ∀ a, k * ad L₁ ℂ a = ad L₁ ℂ (k *ᵥ a) * k) (a : MatrixMvPolynomialCondition n ℂ) :
    flipCondition_10 J J' ε k * ad L ℂ a = ad L ℂ (flipCondition_10 J J' ε k *ᵥ a) * flipCondition_10 J J' ε k := by
  have hg : ∀ x, ε * ad L ℂ x = ad L ℂ x * ε := h.g
  have hQc : (1 - ε) ∈ cenImpl L ℂ := h.hQc
  set b' := J' *ᵥ (k *ᵥ (J *ᵥ a)) with hb'
  have hgvImpl : flipCondition_10 J J' ε k *ᵥ a = b' + (1 - ε) *ᵥ a := by
    unfold flipCondition_10
    rw [Matrix.add_mulVec, hb']
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hJb : J *ᵥ b' = k *ᵥ (J *ᵥ a) := by
    have e : J * (J' * (k * J)) = k * J := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← coreInProof, Matrix.mul_assoc, h.mulEqJ]
    rw [hb']
    simp only [Matrix.mulVec_mulVec, e]
  have hExpEqBy_3 : ε *ᵥ b' = b' := by
    rw [hb']
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h.c]
  have hMulEqMulIdentity_5 : ε * ad L ℂ b' = ad L ℂ b' := by rw [← mulIdentity_1500 L h.g, hExpEqBy_3]
  have hAε : J * ad L ℂ a * ε = J * ad L ℂ a := by
    rw [Matrix.mul_assoc, ← hg a, ← Matrix.mul_assoc, h.b]
  have e1 : J * ad L ℂ b' * J' * k = k * J * ad L ℂ a * J' := by
    calc J * ad L ℂ b' * J' * k = ad L₁ ℂ (J *ᵥ b') * k := by rw [h.f]
      _ = ad L₁ ℂ (k *ᵥ (J *ᵥ a)) * k := by rw [hJb]
      _ = k * ad L₁ ℂ (J *ᵥ a) := (hH _).symm
      _ = k * J * ad L ℂ a * J' := by rw [h.f]; simp only [Matrix.mul_assoc]
  have key : ad L ℂ b' * (J' * k * J) = J' * k * J * ad L ℂ a := by
    calc ad L ℂ b' * (J' * k * J) = ε * ad L ℂ b' * (J' * k * J) := by rw [hMulEqMulIdentity_5]
      _ = J' * (J * ad L ℂ b' * J' * k) * J := by rw [← h.a]; simp only [Matrix.mul_assoc]
      _ = J' * (k * J * ad L ℂ a * J') * J := by rw [e1]
      _ = J' * k * (J * ad L ℂ a * ε) := by rw [← h.a]; simp only [Matrix.mul_assoc]
      _ = J' * k * J * ad L ℂ a := by rw [hAε]; simp only [Matrix.mul_assoc]
  have hBMemRoots : ad L ℂ b' * (1 - ε) = 0 := by
    calc ad L ℂ b' * (1 - ε) = ε * ad L ℂ b' * (1 - ε) := by rw [hMulEqMulIdentity_5]
      _ = ad L ℂ b' * ε * (1 - ε) := by rw [hg b']
      _ = 0 := by rw [mul_assoc, h.mulEqZero_2, mul_zero]
  have t3Impl : (1 - ε) * ad L ℂ a * (J' * k * J) = 0 := by
    rw [h.hQc a, mul_assoc, ← Matrix.mul_assoc (1 - ε) (J' * k) J, ← Matrix.mul_assoc (1 - ε) J' k, h.mulEqZero_37,
      Matrix.zero_mul, Matrix.zero_mul, mul_zero]
  have univPiFinset : (1 - ε) * ad L ℂ a * (1 - ε) = (1 - ε) * ad L ℂ a := by rw [h.hQc a, mul_assoc, h.mulEqSub_13]
  have hFlipConditionEqAdd : ad L ℂ (flipCondition_10 J J' ε k *ᵥ a) = ad L ℂ b' + (1 - ε) * ad L ℂ a := by
    rw [hgvImpl, PureShimura.L.addIdentity_2, mulIdentity_1500 L hQc]
  rw [hFlipConditionEqAdd]
  show (J' * k * J + (1 - ε)) * ad L ℂ a = (ad L ℂ b' + (1 - ε) * ad L ℂ a) * (J' * k * J + (1 - ε))
  calc (J' * k * J + (1 - ε)) * ad L ℂ a = J' * k * J * ad L ℂ a + (1 - ε) * ad L ℂ a := add_mul _ _ _
    _ = ad L ℂ b' * (J' * k * J) + ad L ℂ b' * (1 - ε) +
        ((1 - ε) * ad L ℂ a * (J' * k * J) + (1 - ε) * ad L ℂ a * (1 - ε)) := by
        rw [key, hBMemRoots, t3Impl, univPiFinset, add_zero, zero_add]
    _ = (ad L ℂ b' + (1 - ε) * ad L ℂ a) * (J' * k * J + (1 - ε)) := by rw [add_mul, mul_add, mul_add]

theorem mulIdentity_1141 {y₀ : MatrixMvPolynomialCondition n ℝ} (hL : y₀ ∈ pts L) {y₁ : MatrixMvPolynomialCondition n₁ ℝ} (hL₁ : y₁ ∈ pts L₁) {T : FlipCondition n ℂ} (hT : T ∈ cenImpl L ℂ) :
    ∃ z : ℂ, T * ε = z • ε := by
  have hPowEqBy_172 : T * ε = ε * T := mulIdentity_1261 hL hT h.g
  have hT' : ∀ x, T * ad L ℂ x = ad L ℂ x * T := hT
  have hg : ∀ x, ε * ad L ℂ x = ad L ℂ x * ε := h.g
  have hP : ∀ x, J * J' * ad L₁ ℂ x = ad L₁ ℂ x * (J * J') := h.d
  have hQ1Impl : (1 - J * J') ∈ cenImpl L₁ ℂ := fun x => by rw [sub_mul, mul_sub, one_mul, mul_one, hP x]
  have hMvPolynomialIdentity_37 : ∀ x, (1 - J * J') * ad L₁ ℂ x = ad L₁ ℂ x * (1 - J * J') := hQ1Impl
  have z1Impl : J * T * J' * (1 - J * J') = 0 := by
    rw [mul_sub, mul_one, Matrix.mul_assoc (J * T) J' (J * J'), h.mulIdentity_888, sub_self]
  have z2Impl : (1 - J * J') * (J * T * J') = 0 := by
    have e : J * J' * (J * T * J') = J * T * J' := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.mulEqJ]
    rw [sub_mul, one_mul, e, sub_self]
  have hc : ∀ c, J * T * J' * (J * ad L ℂ c * J') = J * ad L ℂ c * J' * (J * T * J') := fun c => by
    calc J * T * J' * (J * ad L ℂ c * J') = J * (T * (ε * ad L ℂ c)) * J' := by
          rw [← h.a]; simp only [Matrix.mul_assoc]
      _ = J * (ad L ℂ c * (ε * T)) * J' := by
          rw [hg c, ← mul_assoc, hT' c, mul_assoc, ← hPowEqBy_172, hPowEqBy_172]
      _ = J * ad L ℂ c * J' * (J * T * J') := by rw [← h.a]; simp only [Matrix.mul_assoc]
  have hT₁ : J * T * J' ∈ cenImpl L₁ ℂ := by
    show ∀ y, J * T * J' * ad L₁ ℂ y = ad L₁ ℂ y * (J * T * J')
    intro y
    have hy : ad L₁ ℂ y = J * ad L ℂ (J' *ᵥ y) * J' + (1 - J * J') * ad L₁ ℂ y := by
      rw [← h.f, ← mulIdentity_1500 L₁ hQ1Impl, ← PureShimura.L.addIdentity_2, Matrix.mulVec_mulVec, sub_mulVec, one_mulVec, add_sub_cancel]
    rw [hy, mul_add, add_mul, hc, ← mul_assoc, z1Impl, zero_mul, hMvPolynomialIdentity_37 y, mul_assoc, z2Impl, mul_zero]
  obtain ⟨z, hz⟩ := h.e _ hT₁
  refine ⟨z, ?_⟩
  have e2 : J' * (J * T * J' * J) = T * ε := by
    calc J' * (J * T * J' * J) = (J' * J) * T * (J' * J) := by simp only [Matrix.mul_assoc]
      _ = T * ε := by rw [h.a, ← hPowEqBy_172, mul_assoc, h.eeImpl]
  rw [← e2, hz, Matrix.mul_smul, h.a]

theorem mulIdentity_937 {y₀ : MatrixMvPolynomialCondition n ℝ} (hL : y₀ ∈ pts L) {y₁ : MatrixMvPolynomialCondition n₁ ℝ} (hL₁ : y₁ ∈ pts L₁) {T : FlipCondition n ℂ} (hT : T ∈ cenImpl L ℂ) :
    T * flipCondition_10 J J' ε k = flipCondition_10 J J' ε k * T := by
  obtain ⟨z, hz⟩ := mulIdentity_1141 h hL hL₁ hT
  have hPowEqBy_172 : T * ε = ε * T := mulIdentity_1261 hL hT h.g
  have hMulEqMatrix_9 : T * J' = z • J' := by rw [← h.c, ← Matrix.mul_assoc, hz, Matrix.smul_mul]
  have conjInProof_14 : J * T = z • J := by rw [← h.b, Matrix.mul_assoc, ← hPowEqBy_172, hz, Matrix.mul_smul]
  unfold flipCondition_10
  rw [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, hPowEqBy_172, ← Matrix.mul_assoc T (J' * k) J,
    ← Matrix.mul_assoc T J' k, hMulEqMatrix_9, Matrix.mul_assoc (J' * k) J T, conjInProof_14]
  simp only [Matrix.smul_mul, Matrix.mul_smul]
end flipCondition_10

section kfInProof_6
variable {n : ℕ}

theorem singleIdentity_166 {L : LieLattice n} {R : Type} [CommRing R] {g : FlipCondition n R} :
    PureShimura.L.MvPolynomialIsHomogeneousCondition L g ↔ ∀ i, g * (L.c i).map (Int.cast : ℤ → R) = ad L R (g *ᵥ Pi.single i 1) * g := by
  constructor
  · intro h i
    have h' : ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g := h
    have := h' (Pi.single i 1)
    rwa [singleCast_2] at this
  · intro h
    show ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g
    intro x
    have e1 : x = ∑ i, x i • (Pi.single i 1 : Fin n → R) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc g * ad L R x = g * ad L R (∑ i, x i • Pi.single i 1) := by rw [← e1]
      _ = ∑ i, x i • (g * (L.c i).map (Int.cast : ℤ → R)) := by
          rw [PureShimura.L.sumIdentity_2, Finset.mul_sum]; simp only [PureShimura.L.matrixMapSmulEq, singleCast_2, Matrix.mul_smul]
      _ = ∑ i, x i • (ad L R (g *ᵥ Pi.single i 1) * g) := by simp only [h]
      _ = ad L R (g *ᵥ ∑ i, x i • Pi.single i 1) * g := by
          rw [Matrix.mulVec_sum, PureShimura.L.sumIdentity_2, Finset.sum_mul]
          simp only [Matrix.mulVec_smul, PureShimura.L.matrixMapSmulEq, Matrix.smul_mul]
      _ = ad L R (g *ᵥ x) * g := by rw [← e1]

theorem singleIdentity_176 {K : Type} [Field K] (κ : K →+* ℂ) (g : FlipCondition n K) (i : Fin n) :
    (fun j => κ ((g *ᵥ Pi.single i 1) j)) = g.map κ *ᵥ Pi.single i 1 := by
  ext j
  rw [RingHom.map_mulVec]
  congr 1
  ext m
  by_cases hm : m = i
  · subst hm; simp
  · simp [Pi.single_apply, hm]

theorem singleIdentityMatrix {L : LieLattice n} {K : Type} [Field K] (κ : K →+* ℂ) {g : FlipCondition n K}
    (h : ∀ y, g.map κ * ad L ℂ y = ad L ℂ (g.map κ *ᵥ y) * g.map κ) : PureShimura.L.MvPolynomialIsHomogeneousCondition L g := by
  rw [singleIdentity_166]
  intro i
  refine Matrix.map_injective κ.injective ?_
  simp only [Matrix.map_mul (f := κ), matrixSumApplyGt_4]
  have e1 : ((L.c i).map (Int.cast : ℤ → K)).map κ = (L.c i).map (Int.cast : ℤ → ℂ) := by ext; simp
  rw [e1, singleIdentity_176, ← singleCast_2 L ℂ i]
  exact h _

theorem mulIdentity_1559 {L : LieLattice n} {K : Type} [Field K] (κ : K →+* ℂ) {g : FlipCondition n K} (h : PureShimura.L.MvPolynomialIsHomogeneousCondition L g) :
    ∀ y, g.map κ * ad L ℂ y = ad L ℂ (g.map κ *ᵥ y) * g.map κ := by
  have hC : PureShimura.L.MvPolynomialIsHomogeneousCondition L (g.map κ) := by
    rw [singleIdentity_166] at h ⊢
    intro i
    have h1 := congrArg (fun M => M.map κ) (h i)
    simp only [Matrix.map_mul (f := κ), matrixSumApplyGt_4] at h1
    have e1 : ((L.c i).map (Int.cast : ℤ → K)).map κ = (L.c i).map (Int.cast : ℤ → ℂ) := by ext; simp
    rw [e1, singleIdentity_176] at h1
    exact h1
  exact hC

theorem mulIdentity_1041 {L : LieLattice n} {K : Type} [Field K] (κ : K →+* ℂ) {g : FlipCondition n K}
    (h : ∀ T ∈ cenImpl L ℂ, T * g.map κ = g.map κ * T) : ∀ T ∈ cenImpl L K, T * g = g * T := fun T hT =>
  Matrix.map_injective κ.injective (by simp only [Matrix.map_mul (f := κ)]; exact h _ (cenMembership_2 L κ hT))

theorem mulIdentity_1300 (L : LieLattice n) (K : Type) [Field K] (κ : K →+* ℂ) {k : FlipCondition n K}
    (hk : ∀ T ∈ cenImpl L K, T * k = k * T) : ∀ T ∈ cenImpl L ℂ, k.map κ * T = T * k.map κ := by
  haveI : CharZero K := RingHom.charZero κ
  intro T hT
  refine mulIdentity_913 L hT fun ω hω => ?_
  have hAlgebraMapIdentity_66 : ω.map (Rat.cast : ℚ → K) ∈ cenImpl L K := by
    rw [iffCenCast] at hω ⊢
    intro i
    have h1 := congrArg (fun M => M.map (Rat.castHom K)) (hω i)
    simp only [Matrix.map_mul (f := Rat.castHom K)] at h1
    have e : ((L.c i).map (Int.cast : ℤ → ℚ)).map (Rat.castHom K) = (L.c i).map (Int.cast : ℤ → K) := by ext; simp
    rw [e] at h1
    exact h1
  have h1 := congrArg (fun M => M.map κ) (hk _ hAlgebraMapIdentity_66)
  simp only [Matrix.map_mul (f := κ)] at h1
  have e : (ω.map (Rat.cast : ℚ → K)).map κ = ω.map (Rat.cast : ℚ → ℂ) := by ext; simp
  rw [e] at h1
  exact h1.symm

theorem cenEqMul {L : LieLattice n} {K : Type} [Field K] {g : GL (Fin n) K} (hg : g ∈ G L K) :
    PureShimura.L.MvPolynomialIsHomogeneousCondition L (g : FlipCondition n K) ∧ PureShimura.L.MvPolynomialIsHomogeneousCondition L ((g⁻¹ : GL (Fin n) K) : FlipCondition n K) ∧ (∀ T ∈ cenImpl L K, T * (g : FlipCondition n K) = g * T) ∧
      ∀ T ∈ cenImpl L K, T * ((g⁻¹ : GL (Fin n) K) : FlipCondition n K) = (g⁻¹ : GL (Fin n) K) * T := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨a1, a2⟩ := (Submonoid.mem_units_iff _ _).1 h1
  obtain ⟨c1, c2⟩ := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨a1, a2, Submonoid.mem_centralizer_iff.1 c1, Submonoid.mem_centralizer_iff.1 c2⟩

theorem gMembership_27 {L : LieLattice n} {K : Type} [Field K] (g : GL (Fin n) K) (a1 : PureShimura.L.MvPolynomialIsHomogeneousCondition L (g : FlipCondition n K))
    (a2 : PureShimura.L.MvPolynomialIsHomogeneousCondition L ((g⁻¹ : GL (Fin n) K) : FlipCondition n K)) (c1 : ∀ T ∈ cenImpl L K, T * (g : FlipCondition n K) = g * T)
    (c2 : ∀ T ∈ cenImpl L K, T * ((g⁻¹ : GL (Fin n) K) : FlipCondition n K) = (g⁻¹ : GL (Fin n) K) * T) : g ∈ G L K :=
  Subgroup.mem_inf.2 ⟨(Submonoid.mem_units_iff _ _).2 ⟨a1, a2⟩,
    (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.mem_centralizer_iff.2 c1, Submonoid.mem_centralizer_iff.2 c2⟩⟩
end kfInProof_6

section toFunMulInv
variable {D D₁ : Dt} {F : snocLast} {ε : FlipCondition D.n ℂ} {q : ℕ} (b : Bc D D₁ F ε q)

theorem matrixMapApplyEq_7 {K : Type} [Field K] (κ : K →+* ℂ) (k : FlipCondition D.n K) : (b.ext K k).map κ = b.ext ℂ (k.map κ) := by
  ext p r
  simp only [Bc.ext, Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, idealEqTop, map_sum, map_mul, map_intCast]

theorem kfEq_2 {K : Type} [Field K] (κ : K →+* ℂ) {a c : Type} (A : Matrix a c ℤ) : (idealEqTop K A).map κ = idealEqTop ℂ A := by
  ext; simp [idealEqTop]

theorem oneIdentity_458 (K : Type) [Field K] : b.ext K 1 = 1 := by
  unfold Bc.ext
  simp only [Matrix.mul_one]
  exact sumEqOne_14 b K

variable (hε : ε ∈ cenImpl D.L ℂ) (K : Type) [Field K] (κ : K →+* ℂ)
include hε κ

theorem mulIdentity_1005 {k k' : FlipCondition D.n K} (hk : ∀ T ∈ cenImpl D.L K, T * k = k * T) (hk' : ∀ T ∈ cenImpl D.L K, T * k' = k' * T) :
    b.ext K k * b.ext K k' = b.ext K (k * k') := by
  have c1 := mulIdentity_1300 D.L K κ hk
  have c2 := mulIdentity_1300 D.L K κ hk'
  have c3Impl : ∀ T ∈ cenImpl D.L ℂ, (k.map κ * k'.map κ) * T = T * (k.map κ * k'.map κ) := fun T hT => by
    rw [mul_assoc, c2 T hT, ← mul_assoc, c1 T hT, mul_assoc]
  refine Matrix.map_injective κ.injective ?_
  simp only [Matrix.map_mul (f := κ), matrixMapApplyEq_7]
  rw [ratMulIdentityGt b hε _ c1, ratMulIdentityGt b hε _ c2, ratMulIdentityGt b hε _ c3Impl,
    kfIdentity b hε _ _ (fun σ _ => c2 _ ((kfInProof b hε).mapDomainEqDegree σ).g)]

theorem mulIdentity_1368 {k : FlipCondition D.n K} (hk : ∀ T ∈ cenImpl D.L K, T * k = k * T) (hH : PureShimura.L.MvPolynomialIsHomogeneousCondition D.L k) :
    PureShimura.L.MvPolynomialIsHomogeneousCondition D₁.L (b.ext K k) :=
  singleIdentityMatrix κ (fun y => by
    have c1 := mulIdentity_1300 D.L K κ hk
    rw [matrixMapApplyEq_7, ratMulIdentityGt b hε _ c1]
    exact mulIdentity_1165 b hε _ (fun σ _ => c1 _ ((kfInProof b hε).mapDomainEqDegree σ).g) (fun σ _ => mulIdentity_1559 κ hH) y)

theorem mulIdentity_1308 {k : FlipCondition D.n K} (hk : ∀ T ∈ cenImpl D.L K, T * k = k * T) :
    ∀ T ∈ cenImpl D₁.L K, T * b.ext K k = b.ext K k * T :=
  mulIdentity_1041 κ (fun T hT => by
    rw [matrixMapApplyEq_7, ratMulIdentityGt b hε _ (mulIdentity_1300 D.L K κ hk)]
    exact mulIdentity_953 b hε _ hT)

theorem mulIdentity_923 {k : FlipCondition D.n K} (hk : ∀ T ∈ cenImpl D.L K, T * k = k * T) :
    b.ext K k * idealEqTop K b.ι = idealEqTop K b.ι * k := by
  refine Matrix.map_injective κ.injective ?_
  simp only [Matrix.map_mul (f := κ), matrixMapApplyEq_7, kfEq_2]
  rw [ratMulIdentityGt b hε _ (mulIdentity_1300 D.L K κ hk)]
  exact mulIdentity_1274 b hε _ (mulIdentity_1300 D.L K κ hk)

theorem mulIdentity_1128 {k : FlipCondition D.n K} (hk : ∀ T ∈ cenImpl D.L K, T * k = k * T) (σ : ℂ ≃+* ℂ) :
    b.J'.map σ * (b.ext K k).map κ = k.map κ * b.J'.map σ := by
  have c1 := mulIdentity_1300 D.L K κ hk
  rw [matrixMapApplyEq_7, ratMulIdentityGt b hε _ c1]
  obtain ⟨τ₀, -, -, e⟩ := mulIdentity_1323 b hε (fun _ => k.map κ) (fun σ _ => c1 _ ((kfInProof b hε).mapDomainEqDegree σ).g) σ
  exact e

def toFunMulInv : G D.L K →* G D₁.L K where
  toFun k := ⟨⟨b.ext K k.1.1, b.ext K (k⁻¹).1.1,
      by
        have e : k.1.1 * (k⁻¹).1.1 = 1 := k.1.mul_inv
        rw [mulIdentity_1005 b hε K κ (cenEqMul k.2).2.2.1 (cenEqMul k⁻¹.2).2.2.1, e, oneIdentity_458],
      by
        have e : (k⁻¹).1.1 * k.1.1 = 1 := k.1.inv_mul
        rw [mulIdentity_1005 b hε K κ (cenEqMul k⁻¹.2).2.2.1 (cenEqMul k.2).2.2.1, e, oneIdentity_458]⟩,
    gMembership_27 _ (mulIdentity_1368 b hε K κ (cenEqMul k.2).2.2.1 (cenEqMul k.2).1)
      (mulIdentity_1368 b hε K κ (cenEqMul k⁻¹.2).2.2.1 (cenEqMul k⁻¹.2).1)
      (mulIdentity_1308 b hε K κ (cenEqMul k.2).2.2.1) (mulIdentity_1308 b hε K κ (cenEqMul k⁻¹.2).2.2.1)⟩
  map_one' := Subtype.ext (Units.ext (oneIdentity_458 b K))
  map_mul' k k' := Subtype.ext (Units.ext (mulIdentity_1005 b hε K κ (cenEqMul k.2).2.2.1 (cenEqMul k'.2).2.2.1).symm)

theorem mulIdentity_1156 : ∃ Φ : G D.L K →* G D₁.L K, ∀ k, (Φ k).1.1 = b.ext K k.1.1 ∧
    (Φ k).1.1 * idealEqTop K b.ι = idealEqTop K b.ι * k.1.1 ∧
      ∀ σ : ℂ ≃+* ℂ, b.J'.map σ * (Φ k).1.1.map κ = k.1.1.map κ * b.J'.map σ :=
  ⟨toFunMulInv b hε K κ, fun k => ⟨rfl, mulIdentity_923 b hε K κ (cenEqMul k.2).2.2.1,
    fun σ => mulIdentity_1128 b hε K κ (cenEqMul k.2).2.2.1 σ⟩⟩
end toFunMulInv

section kfInProof_7
variable {D D₁ : Dt} {F : snocLast} {ε : FlipCondition D.n ℂ} {q : ℕ} (b : Bc D D₁ F ε q) (hε : ε ∈ cenImpl D.L ℂ)
include hε

theorem mulIdentity_1279 (σ : ℂ ≃+* ℂ) (k : GL (Fin D₁.n) ℂ) (hk : k ∈ G D₁.L ℂ) : ∃ k₀ ∈ G D.L ℂ,
    b.J'.map σ * k.1 = k₀.1 * b.J'.map σ ∧ k₀.1 * (1 - ε.map σ) = 1 - ε.map σ := by
  have h := (kfInProof b hε).mapDomainEqDegree σ
  obtain ⟨a1, a2, c1, c2⟩ := cenEqMul hk
  have coreInProof : (k : FlipCondition D₁.n ℂ) * (b.J.map σ * b.J'.map σ) = (b.J.map σ * b.J'.map σ) * (k : FlipCondition D₁.n ℂ) :=
    (c1 _ h.d).symm
  have hkP' : ((k⁻¹ : GL (Fin D₁.n) ℂ) : FlipCondition D₁.n ℂ) * (b.J.map σ * b.J'.map σ) =
      (b.J.map σ * b.J'.map σ) * ((k⁻¹ : GL (Fin D₁.n) ℂ) : FlipCondition D₁.n ℂ) := (c2 _ h.d).symm
  let k₀ : GL (Fin D.n) ℂ := ⟨flipCondition_10 (b.J.map σ) (b.J'.map σ) (ε.map σ) (k : FlipCondition D₁.n ℂ),
    flipCondition_10 (b.J.map σ) (b.J'.map σ) (ε.map σ) ((k⁻¹ : GL (Fin D₁.n) ℂ) : FlipCondition D₁.n ℂ),
    by rw [mulIdentity_1064 h coreInProof, k.mul_inv, oneIdentity_425 h],
    by rw [mulIdentity_1064 h hkP', k.inv_mul, oneIdentity_425 h]⟩
  refine ⟨k₀, gMembership_27 _ (fun a => mulIdentity_1288 h coreInProof a1 a) (fun a => mulIdentity_1288 h hkP' a2 a)
    (fun T hT => mulIdentity_937 h D.mem D₁.mem hT) (fun T hT => mulIdentity_937 h D.mem D₁.mem hT), mulIdentity_1186 h coreInProof, mulEqSub_14 h⟩
end kfInProof_7

section zIdentity_87
open IntermediateField

theorem algebraMapIdentity_424 {A : Type} [Field A] [Algebra A ℂ] {t : Set ℂ} (ht : IsTranscendenceBasis A ((↑) : t → ℂ))
    (e : Algebra.adjoin A (Set.range ((↑) : t → ℂ)) ≃+* Algebra.adjoin A (Set.range ((↑) : t → ℂ))) :
    ∃ σ : ℂ ≃+* ℂ, ∀ s, σ (algebraMap _ ℂ s) = algebraMap _ ℂ (e s) := by
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : t → ℂ) ht
  exact ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun s => IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e s⟩

theorem algebraMapIdentity_614 {A : Type} [Field A] [Algebra A ℂ] {t : Set ℂ} (ht : IsTranscendenceBasis A ((↑) : t → ℂ))
    (α : A ≃+* A) : ∃ σ : ℂ ≃+* ℂ, ∀ a : A, σ (algebraMap A ℂ a) = algebraMap A ℂ (α a) := by
  let e := (ht.1.aevalEquiv.symm.toRingEquiv.trans (MvPolynomial.mapEquiv (↥t) α)).trans ht.1.aevalEquiv.toRingEquiv
  obtain ⟨σ, hσ⟩ := algebraMapIdentity_424 ht e
  refine ⟨σ, fun a => ?_⟩
  have h1 := hσ (algebraMap A _ a)
  have e1 : e (algebraMap A _ a) = algebraMap A _ (α a) := by
    simp only [e, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    try rfl
  rw [e1, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h1
  exact h1

theorem mvPolynomialIdentity_467 {ι : Type} (A : Type) [CommRing A] (i₀ : ι) :
    ∃ φ : MvPolynomial ι A ≃ₐ[A] MvPolynomial ι A, φ (MvPolynomial.X i₀) = MvPolynomial.X i₀ + 1 := by
  classical
  let f : ι → MvPolynomial ι A := fun i => MvPolynomial.X i + if i = i₀ then 1 else 0
  let g : ι → MvPolynomial ι A := fun i => MvPolynomial.X i - if i = i₀ then 1 else 0
  refine ⟨AlgEquiv.ofAlgHom (MvPolynomial.aeval f) (MvPolynomial.aeval g) ?_ ?_, ?_⟩
  · apply MvPolynomial.algHom_ext; intro i
    by_cases h : i = i₀ <;> simp [f, g, h]
  · apply MvPolynomial.algHom_ext; intro i
    by_cases h : i = i₀ <;> simp [f, g, h]
  · simp [f]

theorem addIdentity_870 {A : Type} [Field A] [Algebra A ℂ] {t : Set ℂ} (ht : IsTranscendenceBasis A ((↑) : t → ℂ))
    {z : ℂ} (hz : z ∈ t) : ∃ σ : ℂ ≃+* ℂ, σ z = z + 1 := by
  obtain ⟨φ, hφ⟩ := mvPolynomialIdentity_467 (ι := t) A ⟨z, hz⟩
  let e := (ht.1.aevalEquiv.symm.toRingEquiv.trans φ.toRingEquiv).trans ht.1.aevalEquiv.toRingEquiv
  obtain ⟨σ, hσ⟩ := algebraMapIdentity_424 ht e
  refine ⟨σ, ?_⟩
  have hX : algebraMap _ ℂ (ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩)) = z := by
    rw [ht.1.algebraMap_aevalEquiv, MvPolynomial.aeval_X]
  have h1 := hσ (ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩))
  have e1 : e (ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩)) = ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩ + 1) := by
    simp only [e, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.symm_apply_apply, hφ]
  rw [e1, hX] at h1
  simpa only [map_add, map_one, hX] using h1

theorem memAlgebraicClosureIffDistinct {z : ℂ} (hz : IsAlgebraic ℚ z) (hr : ∀ r : ℚ, (r : ℂ) ≠ z) :
    ∃ α : algebraicClosure ℚ ℂ ≃+* algebraicClosure ℚ ℂ,
      α ⟨z, mem_algebraicClosure_iff.2 hz⟩ ≠ ⟨z, mem_algebraicClosure_iff.2 hz⟩ := by
  classical
  set A := algebraicClosure ℚ ℂ
  set a : A := ⟨z, mem_algebraicClosure_iff.2 hz⟩
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hIntIdentity : IsIntegral ℚ z := hz.isIntegral
  have hm : minpoly ℚ a = minpoly ℚ z :=
    (minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ A ℂ) (algebraMap A ℂ).injective a).symm
  have hdegImpl : 2 ≤ (minpoly ℚ z).natDegree := by
    have h1 := minpoly.natDegree_pos hIntIdentity
    have h2 : (minpoly ℚ z).natDegree ≠ 1 := fun h => by
      obtain ⟨r, hr'⟩ := minpoly.natDegree_eq_one_iff.1 h
      exact hr r (by rw [← hr']; simp)
    omega
  have hsep : (minpoly ℚ z).Separable := (minpoly.irreducible hIntIdentity).separable
  have splitsMinpoly : ((minpoly ℚ z).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hcard := Polynomial.card_rootSet_eq_natDegree (K := ℂ) hsep splitsMinpoly
  have hzmemImpl : z ∈ (minpoly ℚ z).rootSet ℂ := by
    rw [Polynomial.mem_rootSet]; exact ⟨minpoly.ne_zero hIntIdentity, minpoly.aeval ℚ z⟩
  obtain ⟨⟨z', hz'⟩, hNeInProof⟩ := Fintype.exists_ne_of_one_lt_card
    (by convert (show 1 < Fintype.card ↥((minpoly ℚ z).rootSet ℂ) by rw [hcard]; omega))
    (⟨z, hzmemImpl⟩ : ↥((minpoly ℚ z).rootSet ℂ))
  have hne' : z' ≠ z := fun h => hNeInProof (Subtype.ext h)
  rw [Polynomial.mem_rootSet] at hz'
  have hIsAlgebraicEqMinpoly : IsAlgebraic ℚ z' := ⟨minpoly ℚ z, hz'.1, hz'.2⟩
  set a' : A := ⟨z', mem_algebraicClosure_iff.2 hIsAlgebraicEqMinpoly⟩
  have hMinpolyEqBy_7 : a' ∈ (minpoly ℚ a).aroots A := by
    rw [hm, Polynomial.mem_aroots]
    refine ⟨hz'.1, ?_⟩
    apply (algebraMap A ℂ).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact hz'.2
  let ϕ : ℚ⟮a⟯ →ₐ[ℚ] A := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨a', hMinpolyEqBy_7⟩
  let ψ : A →ₐ[ℚ] A := ϕ.liftNormal A
  have hψ : ψ a = a' := by
    have h1 := AlgHom.liftNormal_commutes ϕ A (AdjoinSimple.gen ℚ a)
    rw [AdjoinSimple.algebraMap_gen, algHomAdjoinIntegralEquiv_symm_apply_gen] at h1
    exact h1
  have hbij : Function.Bijective ψ := Algebra.IsAlgebraic.algHom_bijective ψ
  refine ⟨(AlgEquiv.ofBijective ψ hbij).toRingEquiv, ?_⟩
  show ψ a ≠ a
  rw [hψ]
  intro h
  exact hne' (congrArg Subtype.val h)

theorem zIdentity_87 (z : ℂ) (hz : ∀ τ : ℂ ≃+* ℂ, τ z = z) : ∃ r : ℚ, (r : ℂ) = z := by
  by_contra hr
  push_neg at hr
  by_cases halg : IsAlgebraic ℚ z
  · obtain ⟨α, hα⟩ := memAlgebraicClosureIffDistinct halg hr
    obtain ⟨t, ht⟩ := exists_isTranscendenceBasis (algebraicClosure ℚ ℂ) ℂ
    obtain ⟨σ, hσ⟩ := algebraMapIdentity_614 ht α
    have h1 := hσ ⟨z, mem_algebraicClosure_iff.2 halg⟩
    have e0 : algebraMap (algebraicClosure ℚ ℂ) ℂ ⟨z, mem_algebraicClosure_iff.2 halg⟩ = z := rfl
    rw [e0, hz] at h1
    exact hα (Subtype.ext h1.symm)
  · have hT : Transcendental (algebraicClosure ℚ ℂ) z := Transcendental.algebraicClosure halg
    have hs : AlgebraicIndepOn (algebraicClosure ℚ ℂ) id ({z} : Set ℂ) :=
      (algebraicIndependent_singleton_iff (R := algebraicClosure ℚ ℂ)
        (x := fun i : ({z} : Set ℂ) => id (i : ℂ)) ⟨z, rfl⟩).2 hT
    obtain ⟨t, hzt, ht⟩ := exists_isTranscendenceBasis_superset hs
    obtain ⟨σ, hσ⟩ := addIdentity_870 ht (hzt rfl)
    rw [hz] at hσ
    have h1 : (1 : ℂ) = 0 := by linear_combination -hσ
    exact one_ne_zero h1
end zIdentity_87

section kfInProof_8
variable {D D₁ : Dt} {F : snocLast} {ε : FlipCondition D.n ℂ} {q : ℕ} (b : Bc D D₁ F ε q)

noncomputable def kfInProof_2 (ρ : ℂ ≃+* ℂ) : ℂ ≃+* ℂ := Classical.choose (mulEqZero_70 b ρ)

theorem tIdentity_32 (ρ : ℂ ≃+* ℂ) : kfInProof_2 b ρ ∈ b.s ∧ ValuationAlgebraMapCondition F ρ (kfInProof_2 b ρ) ∧ ∀ t ∈ b.s, ValuationAlgebraMapCondition F ρ t → t = kfInProof_2 b ρ :=
  have h := Classical.choose_spec (mulEqZero_70 b ρ)
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem sumIdentity_800 (M : FlipCondition D₁.n ℂ) (hM : IntegralBoundLieCondition F M) (τ : ℂ ≃+* ℂ) :
    (∑ σ ∈ b.s, M.map σ).map τ = ∑ σ ∈ b.s, M.map σ := by
  have e1 : (∑ σ ∈ b.s, M.map σ).map τ = ∑ σ ∈ b.s, M.map (σ.trans τ) := by
    ext p r; simp [Matrix.sum_apply, map_sum]
  rw [e1]
  refine Finset.sum_nbij' (fun σ => kfInProof_2 b (σ.trans τ)) (fun σ => kfInProof_2 b (σ.trans τ.symm))
    (fun σ _ => (tIdentity_32 b _).1) (fun σ _ => (tIdentity_32 b _).1) ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨-, ha, -⟩ := tIdentity_32 b (σ.trans τ)
    obtain ⟨-, -, hu⟩ := tIdentity_32 b ((kfInProof_2 b (σ.trans τ)).trans τ.symm)
    exact (hu σ hσ fun z hz => by simp only [RingEquiv.trans_apply]; rw [← ha z hz]; simp).symm
  · intro σ hσ
    obtain ⟨-, ha, -⟩ := tIdentity_32 b (σ.trans τ.symm)
    obtain ⟨-, -, hu⟩ := tIdentity_32 b ((kfInProof_2 b (σ.trans τ.symm)).trans τ)
    exact (hu σ hσ fun z hz => by simp only [RingEquiv.trans_apply]; rw [← ha z hz]; simp).symm
  · intro σ _
    obtain ⟨-, ha, -⟩ := tIdentity_32 b (σ.trans τ)
    ext p r
    exact ha _ (hM p r)

theorem matrixMulApply_16 {A₀ : FlipCondition D.n ℂ} (hA : IntegralBoundLieCondition F A₀) : IntegralBoundLieCondition F (b.J * A₀ * b.J') := fun i j => by
  simp only [Matrix.mul_apply]
  exact IntermediateField.sum_mem _ fun r _ => IntermediateField.mul_mem _
    (IntermediateField.sum_mem _ fun t _ => IntermediateField.mul_mem _ (b.rat.1 i t) (hA t r)) (b.rat.2.1 r j)

theorem sumIdentity_769 (A₀ : FlipCondition D.n ℂ) : flipCondition_11 b (fun σ => A₀.map σ) = ∑ σ ∈ b.s, (b.J * A₀ * b.J').map σ := by
  unfold flipCondition_11; simp only [mulIdentity_1015]

theorem oneIdentity_259 : flipCondition_11 b (fun _ => 1) = 1 := by
  unfold flipCondition_11
  rw [← b.rat.2.2.2.2.2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.mul_one, mulIdentity_1015]

theorem yIdentity_52 {n : ℕ} (Y : FlipCondition n ℂ) (hY : ∀ τ : ℂ ≃+* ℂ, Y.map τ = Y) :
    ∃ iterateFrobeniusMapMatrix : FlipCondition n ℚ, iterateFrobeniusMapMatrix.map (Rat.cast : ℚ → ℂ) = Y := by
  choose f hf using fun p r => zIdentity_87 (Y p r) (fun τ => congrFun (congrFun (hY τ) p) r)
  exact ⟨Matrix.of f, by ext p r; exact hf p r⟩

variable (hε : ε ∈ cenImpl D.L ℂ)
include hε

theorem existsMvPolynomial_22 (A₀ : GL (Fin D.n) ℂ) (hA₀ : A₀ ∈ G D.L ℂ) (hF : IntegralBoundLieCondition F A₀.1) : ∃ A, b.mvPolynomialInProof_6 A A₀.1 := by
  obtain ⟨a1, a2, c1, c2⟩ := cenEqMul hA₀
  set kf : (ℂ ≃+* ℂ) → FlipCondition D.n ℂ := fun σ => A₀.1.map σ with hkf
  set kf' : (ℂ ≃+* ℂ) → FlipCondition D.n ℂ := fun σ => (A₀⁻¹ : GL (Fin D.n) ℂ).1.map σ with kfFlipCondition
  have hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ := fun σ _ => by
    have := congrArg (fun M => M.map σ) (c1 ε hε)
    simp only [mulIdentity_1015] at this
    exact this.symm
  have hk' : ∀ σ ∈ b.s, kf' σ * ε.map σ = ε.map σ * kf' σ := fun σ _ => by
    have := congrArg (fun M => M.map σ) (c2 ε hε)
    simp only [mulIdentity_1015] at this
    exact this.symm
  have hH : ∀ σ ∈ b.s, ∀ a, kf σ * ad D.L ℂ a = ad D.L ℂ (kf σ *ᵥ a) * kf σ := fun σ _ =>
    mulIdentity_1559 (σ : ℂ →+* ℂ) a1
  have hY : ∀ τ : ℂ ≃+* ℂ, (flipCondition_11 b kf).map τ = flipCondition_11 b kf := fun τ => by
    rw [hkf, sumIdentity_769]; exact sumIdentity_800 b _ (matrixMulApply_16 b hF) τ
  obtain ⟨iterateFrobeniusMapMatrix, hYDvdQ⟩ := yIdentity_52 _ hY
  have hSubalgebraEqBy_5 : iterateFrobeniusMapMatrix.map (Rat.castHom ℂ) = flipCondition_11 b kf := hYDvdQ
  have ecInProof_3 : flipCondition_11 b kf * flipCondition_11 b kf' = 1 := by
    rw [kfIdentity b hε kf kf' hk']
    have e : (fun σ => kf σ * kf' σ) = fun _ => (1 : FlipCondition D.n ℂ) := by
      funext σ
      rw [hkf, kfFlipCondition]
      simp only
      rw [← mulIdentity_1015, show (A₀ : FlipCondition D.n ℂ) * (A₀⁻¹ : GL (Fin D.n) ℂ) = 1 from A₀.mul_inv]
      ext i j; simp [Matrix.one_apply]
    rw [e, oneIdentity_259]
  have hdetImpl : IsUnit iterateFrobeniusMapMatrix.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h1 := congrArg Matrix.det ecInProof_3
    have hd : (iterateFrobeniusMapMatrix.map (Rat.castHom ℂ)).det = (Rat.castHom ℂ) iterateFrobeniusMapMatrix.det := (RingHom.map_det (Rat.castHom ℂ) iterateFrobeniusMapMatrix).symm
    rw [Matrix.det_mul, Matrix.det_one, ← hSubalgebraEqBy_5, hd, h0, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  have hCoeffEqZero : PureShimura.L.MvPolynomialIsHomogeneousCondition D₁.L iterateFrobeniusMapMatrix := singleIdentityMatrix (Rat.castHom ℂ) (fun y => by
    rw [hSubalgebraEqBy_5]; exact mulIdentity_1165 b hε kf hk hH y)
  have hcen : ∀ T ∈ cenImpl D₁.L ℚ, T * iterateFrobeniusMapMatrix = iterateFrobeniusMapMatrix * T := mulIdentity_1041 (Rat.castHom ℂ) (fun T hT => by
    rw [hSubalgebraEqBy_5]; exact mulIdentity_953 b hε kf hT)
  refine ⟨Matrix.nonsingInvUnit iterateFrobeniusMapMatrix hdetImpl, gMembership_27 _ hCoeffEqZero (PureShimura.L.MvPolynomialIsHomogeneousCondition.fderivIdentity hCoeffEqZero (Matrix.mul_nonsing_inv iterateFrobeniusMapMatrix hdetImpl)) hcen
    (fun T hT => ?_), ?_⟩
  · show T * iterateFrobeniusMapMatrix⁻¹ = iterateFrobeniusMapMatrix⁻¹ * T
    calc T * iterateFrobeniusMapMatrix⁻¹ = iterateFrobeniusMapMatrix⁻¹ * (iterateFrobeniusMapMatrix * T) * iterateFrobeniusMapMatrix⁻¹ := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ hdetImpl, one_mul]
      _ = iterateFrobeniusMapMatrix⁻¹ * (T * iterateFrobeniusMapMatrix) * iterateFrobeniusMapMatrix⁻¹ := by rw [hcen T   hT]
      _ = iterateFrobeniusMapMatrix⁻¹ * T := by rw [mul_assoc, mul_assoc,               Matrix.mul_nonsing_inv _ hdetImpl, mul_one]
  · show b.J' * iterateFrobeniusMapMatrix.map (Rat.cast : ℚ → ℂ) = A₀.1 * b.J'
    rw [hYDvdQ]
    obtain ⟨τ₀, -, ha, e⟩ := mulIdentity_1323 b hε kf hk (RingEquiv.refl ℂ)
    have e1 : b.J'.map (RingEquiv.refl ℂ) = b.J' := by ext; simp
    have e2 : kf τ₀ = A₀.1 := by ext i j; exact (ha _ (hF i j)).symm
    rw [e1, e2] at e
    exact e
end kfInProof_8

theorem existsIsTranscendenceBasisSuperset_2 : PtsMatrixCondition := by
  unfold PtsMatrixCondition IsAlgClosedIsTranscendenceBasis
  intro D D₁ F ε q b hε
  exact ⟨fun K _ κ => mulIdentity_1156 b hε K κ, fun A₀ hA₀ hF => existsMvPolynomial_22 b hε A₀ hA₀ hF,
    fun σ k hk => mulIdentity_1279 b hε σ k hk⟩

end PureShimura.AdicIndexBounds
