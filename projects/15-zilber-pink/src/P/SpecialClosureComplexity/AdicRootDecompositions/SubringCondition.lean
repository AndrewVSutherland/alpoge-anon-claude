import Mathlib
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.Val

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix
open L (MvPolynomialIsHomogeneousCondition)

section gen
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {v : Val K}

theorem aEqB_64 {A B : FlipCondition n K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simpa [Matrix.toLin'_apply] using h y)

theorem matrixInProof_382 {ι κ : Type} {r s : ℝ} {A : Matrix ι κ K} (h : matrixInProof_25 v r A) (e : r ≤ s) : matrixInProof_25 v s A :=
  fun i j => (h i j).trans e
theorem subringInProof_197 {ι : Type} {r s : ℝ} {x : ι → K} (h : subringInProof v r x) (e : r ≤ s) : subringInProof v s x := fun i => (h i).trans e
theorem subringInProof_220 {ι : Type} {r : ℝ} {x y : ι → K} (a : subringInProof v r x) (b : subringInProof v r y) : subringInProof v r (x - y) := by
  rw [sub_eq_add_neg]; exact subringInProof.add a fun i => by simpa using b i
theorem subringInProof_274 {ι : Type} {r : ℝ} (h : 0 ≤ r) : subringInProof v r (0 : ι → K) := fun i => by simpa using h

theorem iffEndMemEigenspaceIff_4 {h y : MatrixMvPolynomialCondition n K} {i : ℤ} : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y := by
  simp [wt, Module.End.mem_eigenspace_iff]

theorem yMembership_14 {h y : MatrixMvPolynomialCondition n K} {i j : ℤ} (hj : j ≤ i) (hy : y ∈ wt L h j) : y ∈ lo L h i :=
  (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j hj) hy

theorem mulVecMulVecMulVecSmulMem_8 {h : MatrixMvPolynomialCondition n K} {M : FlipCondition n K} (hM : M * ad L K h = ad L K h * M) {j : ℤ} {y : MatrixMvPolynomialCondition n K}
    (hy : y ∈ wt L h j) : M *ᵥ y ∈ wt L h j := by
  rw [iffEndMemEigenspaceIff_4] at *
  rw [mulVec_mulVec, ← hM, ← mulVec_mulVec, hy, mulVec_smul]

theorem comapMulVecLinMem_2 {h : MatrixMvPolynomialCondition n K} {M : FlipCondition n K} (hM : M * ad L K h = ad L K h * M) (i : ℤ) {y : MatrixMvPolynomialCondition n K}
    (hy : y ∈ lo L h i) : M *ᵥ y ∈ lo L h i := by
  have : lo L h i ≤ (lo L h i).comap M.mulVecLin := iSup₂_le fun j hj z hz => by
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact yMembership_14 hj (mulVecMulVecMulVecSmulMem_8 hM hz)
  exact this hy

theorem aEqB_67 {c : ℕ} {h : MatrixMvPolynomialCondition n K} (hz : Zd L c h) {A B : FlipCondition n K}
    (e : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h i, A *ᵥ y = B *ᵥ y) : A = B := by
  apply aEqB_64
  intro y
  have hle : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L h i) ≤ LinearMap.ker (A - B).mulVecLin :=
    iSup₂_le fun i hi z hz => by simp [sub_mulVec, e i hi z hz]
  have : y ∈ LinearMap.ker (A - B).mulVecLin := hle (by unfold Zd at hz; rw [hz]; exact Submodule.mem_top)
  simpa [sub_mulVec, sub_eq_zero] using this

theorem unfoldTopUnique_2 {c c' : ℕ} {h : MatrixMvPolynomialCondition n K} (hz : Zd L c h) (hc : c ≤ c') : Zd L c' h := by
  unfold Zd at *
  exact top_unique (hz.symm.le.trans (biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩))

theorem mulIdentity_715 {z : FlipCondition n K} (hz : z ∈ cenImpl L K) (a : MatrixMvPolynomialCondition n K) : ad L K (z *ᵥ a) = z * ad L K a := aEqB_64 fun y => by
  have hz' : ∀ x, z * ad L K x = ad L K x * z := hz
  rw [PureShimura.L.mulVecDotProductEq, mulVec_mulVec, ← hz' y, ← mulVec_mulVec, PureShimura.L.mulVecDotProductEq y a, mulVec_neg, neg_neg, mulVec_mulVec]

theorem cenIdentity_3 {g : GL (Fin n) K} (h : g ∈ G L K) : (MvPolynomialIsHomogeneousCondition L g.1 ∧ MvPolynomialIsHomogeneousCondition L g⁻¹.1) ∧
    (∀ z ∈ cenImpl L K, z * g.1 = g.1 * z) ∧ (∀ z ∈ cenImpl L K, z * g⁻¹.1 = g⁻¹.1 * z) := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 h
  have a := (Submonoid.mem_units_iff _ _).1 h1
  have b := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨a, fun z hz => Submonoid.mem_centralizer_iff.1 b.1 z hz, fun z hz => Submonoid.mem_centralizer_iff.1 b.2 z hz⟩

theorem mulIdentity_404 {S : Set (FlipCondition n K)} {g : GL (Fin n) K} (h : g ∈ comapIffValuation_2 S) :
    (∀ z ∈ S, z * g.1 = g.1 * z) ∧ (∀ z ∈ S, z * g⁻¹.1 = g⁻¹.1 * z) := by
  have b := (Submonoid.mem_units_iff _ _).1 h
  exact ⟨fun z hz => Submonoid.mem_centralizer_iff.1 b.1 z hz, fun z hz => Submonoid.mem_centralizer_iff.1 b.2 z hz⟩

theorem gMembership_29 {S T : Set (FlipCondition n K)} (hST : S ⊆ T) {g : GL (Fin n) K} (h : g ∈ comapIffValuation_2 T) : g ∈ comapIffValuation_2 S := by
  have b := (Submonoid.mem_units_iff _ _).1 h
  exact (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.centralizer_le hST b.1, Submonoid.centralizer_le hST b.2⟩

theorem submonoidMemUnitsIffEq {x : MatrixMvPolynomialCondition n K} {g : GL (Fin n) K} (h : g ∈ rangeIdentity_2 x) : g.1 *ᵥ x = x ∧ g⁻¹.1 *ᵥ x = x :=
  (Submonoid.mem_units_iff _ _).1 h

theorem gMemMatrix {r : ℝ} {g : GL (Fin n) K} (h : g ∈ mvPolynomialInProof_23 L v r) : g ∈ G L K ∧ matrixInProof_25 v 1 g.1 ∧ matrixInProof_25 v 1 g⁻¹.1 := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 h
  have b := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨h1, b.1.1, b.2.1⟩

theorem subringInProof_182 {h : MatrixMvPolynomialCondition n K} {r : ℝ} {g : GL (Fin n) K} (hg : g ∈ intermediateFieldAlgebraicClosure L v h r) : ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s →
    subringInProof v s x → ∃ y ∈ lo L h i, subringInProof v s y ∧ subringInProof v (|r| * s) (g.1 *ᵥ x - y) := ((Submonoid.mem_units_iff _ _).1 hg).1.2

end gen

section memUnitsIff_4
variable {l : ℕ} [Fact l.Prime]
theorem valueNeZero_438 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
theorem lBound_9 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
theorem powBoundInProof_255 (β : ℕ) : (1 : ℝ) ≤ (l : ℝ) ^ β := one_le_pow₀ lBound_9
end memUnitsIff_4

section oneLtLog
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)

theorem mulIdentity_1040 : ad L ℚ_[l] d.x = d.e₁ * ad L ℚ_[l] d.x := by
  conv_lhs => rw [← d.cut.2.2.2.1]
  exact mulIdentity_715 d.cut.1 d.x

theorem yMembership_26 {y : MatrixMvPolynomialCondition n ℚ_[l]} (hy : d.e₁ *ᵥ y = 0) : y ∈ wt L d.x 0 := by
  rw [iffEndMemEigenspaceIff_4]
  have hc : ∀ x, d.e₁ * ad L ℚ_[l] x = ad L ℚ_[l] x * d.e₁ := d.cut.1
  rw [mulIdentity_1040 d, hc, ← mulVec_mulVec, hy, mulVec_zero]; simp

theorem mulIdentity_842 : ad L ℚ_[l] d.x * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * ad L ℚ_[l] d.x := by
  have h0 : ad L ℚ_[l] d.x *ᵥ d.h' = 0 := by simpa [iffEndMemEigenspaceIff_4] using yMembership_26 d d.cut.2.2.2.2
  have := PureShimura.L.mulIdentity_3 (L := L) d.x d.h'
  rw [h0, PureShimura.L.valueEqZero] at this
  exact sub_eq_zero.1 this.symm

theorem mulEqZero_49 : ad L ℚ_[l] d.h' * d.e₁ = 0 := by
  have hc : ∀ x, d.e₁ * ad L ℚ_[l] x = ad L ℚ_[l] x * d.e₁ := d.cut.1
  rw [← hc, ← mulIdentity_715 d.cut.1, d.cut.2.2.2.2, PureShimura.L.valueEqZero]

theorem powIdentity_815 {i : ℤ} {y : MatrixMvPolynomialCondition n ℚ_[l]} (hy : y ∈ wt L d.x i) : d.t₀.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y :=
  d.tt.2.2 i y hy

theorem powIdentity_260 {i : ℤ} {y : MatrixMvPolynomialCondition n ℚ_[l]} (hy : y ∈ wt L d.x i) :
    d.t₀⁻¹.1 *ᵥ y = (l : ℚ_[l]) ^ (-((a : ℤ) * i)) • y := by
  have h1 : d.t₀⁻¹.1 *ᵥ (d.t₀.1 *ᵥ y) = y := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  rw [powIdentity_815 d hy, mulVec_smul] at h1
  conv_rhs => rw [← h1]
  rw [smul_smul, _root_.zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ valueNeZero_438), one_smul]

theorem commuteInProof_28 {M : FlipCondition n ℚ_[l]} (hM : M * ad L ℚ_[l] d.x = ad L ℚ_[l] d.x * M) :
    Commute d.t₀.1 M ∧ Commute d.t₀⁻¹.1 M := by
  constructor <;> refine aEqB_67 d.ty.1.cardIdentityEqZero.2.1 fun i _ y hy => ?_ <;> rw [← mulVec_mulVec, ← mulVec_mulVec]
  · rw [powIdentity_815 d (mulVecMulVecMulVecSmulMem_8 hM hy), powIdentity_815 d hy, mulVec_smul]
  · rw [powIdentity_260 d (mulVecMulVecMulVecSmulMem_8 hM hy), powIdentity_260 d hy, mulVec_smul]

theorem mulIdentity_407 : d.t₀.1 * (1 - d.e₁) = 1 - d.e₁ ∧ d.t₀⁻¹.1 * (1 - d.e₁) = 1 - d.e₁ := by
  have hk : ∀ y, (1 - d.e₁) *ᵥ y ∈ wt L d.x 0 := fun y => yMembership_26 d (by
    rw [mulVec_mulVec, mul_sub, mul_one, d.cut.2.1, sub_self, zero_mulVec])
  constructor <;> refine aEqB_64 fun y => ?_ <;> rw [← mulVec_mulVec]
  · rw [powIdentity_815 d (hk y)]; simp
  · rw [powIdentity_260 d (hk y)]; simp

end oneLtLog

section memUnitsIff_2
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)

variable (L) in
def SubringAdjoinCondition (l β RangeStepCondition_2 c : ℕ) [Fact l.Prime] : Prop := ∀ h, Zd L c h → subringInProof (subIffIdeal l) ((l : ℝ) ^ β) h → ∀ S : Set ℤ,
  ∃ π ∈ Algebra.adjoin ℚ {ad L ℚ_[l] h}, matrixInProof_25 (subIffIdeal l) (((l : ℝ) ^ β) ^ RangeStepCondition_2) π ∧
    ∀ i, ∀ y ∈ wt L h i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = (0 : MatrixMvPolynomialCondition n ℚ_[l]))

theorem existsAdjoinMatrix {RangeStepCondition_2 : ℕ} (hg : SubringAdjoinCondition L l β RangeStepCondition_2 c) : ∃ π : ℤ → FlipCondition n ℚ_[l], ∀ i,
    π i ∈ Algebra.adjoin ℚ {ad L ℚ_[l] d.x} ∧ matrixInProof_25 (subIffIdeal l) (((l : ℝ) ^ β) ^ RangeStepCondition_2) (π i) ∧
    ∀ j, ∀ y ∈ wt L d.x j, (j = i → π i *ᵥ y = y) ∧ (j ≠ i → π i *ᵥ y = 0) := by
  have hc : n + 2 ≤ c := d.ok.1.1
  have hz : Zd L c d.x := unfoldTopUnique_2 d.ty.1.cardIdentityEqZero.2.1 (by omega)
  have hb : subringInProof (subIffIdeal l) ((l : ℝ) ^ β) d.x := d.valuationLePow.1 d.x (by simp)
  choose π hπ using fun i : ℤ => hg d.x hz hb {i}
  exact ⟨π, fun i => ⟨(hπ i).1, (hπ i).2.1, fun j y hy =>
    ⟨fun e => ((hπ i).2.2 j y hy).1 (by simp [e]), fun e => ((hπ i).2.2 j y hy).2 (by simpa using e)⟩⟩⟩

theorem mEqIcc (π : ℤ → FlipCondition n ℚ_[l]) (hπ : ∀ i j, ∀ y ∈ wt L d.x j, (j = i → π i *ᵥ y = y) ∧ (j ≠ i → π i *ᵥ y = 0))
    (f : ℤ → ℚ_[l]) {M : FlipCondition n ℚ_[l]} (hM : ∀ j, ∀ y ∈ wt L d.x j, M *ᵥ y = f j • y) :
    M = ∑ i ∈ Finset.Icc (-2 : ℤ) 2, f i • π i := by
  refine aEqB_67 d.ty.1.cardIdentityEqZero.2.1 fun j hj y hy => ?_
  rw [hM j y hy, Matrix.sum_mulVec, Finset.sum_eq_single j]
  · rw [smul_mulVec, (hπ j j y hy).1 rfl]
  · intro i _ hij; rw [smul_mulVec, (hπ i j y hy).2 (Ne.symm hij), smul_zero]
  · intro hj'; exact absurd (Finset.mem_Icc.2 (by simpa using hj)) hj'

theorem matrixMembership_47 {ι : Type} (s : Finset ι) (f : ι → ℚ_[l]) (π : ι → FlipCondition n ℚ_[l]) {R r : ℝ} (hR : 0 ≤ R)
    (hr : 0 ≤ r) (hf : ∀ i ∈ s, ‖f i‖ ≤ R) (hπ : ∀ i ∈ s, matrixInProof_25 (subIffIdeal l) r (π i)) :
    matrixInProof_25 (subIffIdeal l) (R * r) (∑ i ∈ s, f i • π i) := fun p q => by
  rw [Matrix.sum_apply]
  exact logBound_12 s (mul_nonneg hR hr) fun i hi => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact (map_mul _ _ _).trans_le (mul_le_mul (hf i hi) (hπ i hi p q) ((subIffIdeal l).ν.nonneg _) hR)

theorem normLePow_70 {i : ℤ} (hi : i ∈ Finset.Icc (-2 : ℤ) 2) (s : ℤ) (hs : s = (a : ℤ) * i ∨ s = -((a : ℤ) * i)) :
    ‖(l : ℚ_[l]) ^ s‖ ≤ ((l : ℝ) ^ a) ^ 2 := by
  rw [Padic.norm_p_zpow, ← pow_mul, ← zpow_natCast]
  apply zpow_le_zpow_right₀ lBound_9
  have := Finset.mem_Icc.1 hi
  have ha : (0 : ℤ) ≤ a := by positivity
  push_cast
  rcases hs with rfl | rfl <;> nlinarith

theorem matrixInProof_768 {RangeStepCondition_2 : ℕ} (hg : SubringAdjoinCondition L l β RangeStepCondition_2 c) :
    matrixInProof_25 (subIffIdeal l) (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ RangeStepCondition_2) d.t₀.1 ∧
    matrixInProof_25 (subIffIdeal l) (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ RangeStepCondition_2) d.t₀⁻¹.1 := by
  obtain ⟨π, hπ⟩ := existsAdjoinMatrix d hg
  have hs := mEqIcc d π (fun i j y hy => (hπ i).2.2 j y hy)
  refine ⟨?_, ?_⟩
  · rw [hs (fun i => (l : ℚ_[l]) ^ ((a : ℤ) * i)) (fun j y hy => powIdentity_815 d hy)]
    exact matrixMembership_47 _ _ _ (by positivity) (by positivity) (fun i hi => normLePow_70 hi _ (Or.inl rfl))
      (fun i _ => (hπ i).2.1)
  · rw [hs (fun i => (l : ℚ_[l]) ^ (-((a : ℤ) * i))) (fun j y hy => powIdentity_260 d hy)]
    exact matrixMembership_47 _ _ _ (by positivity) (by positivity) (fun i hi => normLePow_70 hi _ (Or.inr rfl))
      (fun i _ => (hπ i).2.1)

theorem kMemMvPolynomial_2 {C : ℕ} {k : SubsemiringDepSubringCondition n l} (hk : k ∈ d.P C) : k ∈ mvPolynomialInProof_23 L (subIffIdeal l) ((l : ℝ) ^ (C * β))⁻¹ ∧ k ∈ comapIffValuation_2 {d.e, w.1} ∧
    k ∈ intermediateFieldAlgebraicClosure L (subIffIdeal l) d.h' ((l : ℝ) ^ (a + C * β))⁻¹ ∧ k ∈ rangeIdentity_2 (d.x - d.e *ᵥ d.x) := by
  simp only [subInProof_13.P, Subgroup.mem_inf] at hk
  exact ⟨hk.1.1.1.1, hk.1.1.1.2, hk.2, hk.1.1.2⟩

theorem mvPolynomialMembership_63 {κ : SubsemiringDepSubringCondition n l} (hκ : κ ∈ d.K') :
    κ ∈ mvPolynomialInProof_23 L (subIffIdeal l) ‖(3 : ℚ_[l])‖ ∧ κ ∈ intermediateFieldAlgebraicClosure L (subIffIdeal l) d.h' ((l : ℝ) ^ a)⁻¹ := Subgroup.mem_inf.1 hκ

theorem subgroupMemInfMem : t ∈ G L ℚ_[l] ∧ t.1 *ᵥ d.h' = d.h' := by
  have h1 := Subgroup.mem_inf.1 d.tt.1
  have h2 : t ∈ comapIffValuation_2 {δ.1} := gMembership_29 (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) h1.2
  exact ⟨h1.1, (submonoidMemUnitsIffEq (Subgroup.mem_inf.1 ((d.ww.2.2 t h1.1).2.1 h2)).2).1⟩

end memUnitsIff_2

section memUnitsIff
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)

theorem mulIdentity_848 : ad L ℚ_[l] d.x * d.e = d.e * ad L ℚ_[l] (d.e *ᵥ d.x) := by
  have h1 := d.ty.1.mem.2.2.2.1
  rw [PureShimura.L.subIdentity, sub_mul, sub_eq_zero] at h1
  rw [h1]
  exact (d.ty.1.powMemIdeal.2.2 (d.e *ᵥ d.x) (by rw [mulVec_mulVec, d.ty.1.powMemIdeal.1])).1

theorem mulEqZero_74 {z : MatrixMvPolynomialCondition n ℚ_[l]} (hz : ad L ℚ_[l] z * d.e = 0) :
    ad L ℚ_[l] (ad L ℚ_[l] d.x *ᵥ z) * d.e = 0 := by
  rw [PureShimura.L.mulIdentity_3, sub_mul, mul_assoc, hz, mul_assoc, mulIdentity_848 d, ← mul_assoc (ad L ℚ_[l] z), hz]; simp

theorem valueEqZero_1189 {z : MatrixMvPolynomialCondition n ℚ_[l]} (hz : ad L ℚ_[l] z * d.e = 0) : ad L ℚ_[l] (d.e *ᵥ d.x) *ᵥ z = 0 := by
  rw [PureShimura.L.mulVecDotProductEq, mulVec_mulVec, hz, zero_mulVec, neg_zero]

theorem mulEqZero_53 {p : FlipCondition n ℚ_[l]} (hp : p ∈ Algebra.adjoin ℚ {ad L ℚ_[l] d.x}) :
    ∀ z, ad L ℚ_[l] z * d.e = 0 → ad L ℚ_[l] (p *ᵥ z) * d.e = 0 := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx; subst hx
    exact fun z hz => mulEqZero_74 d hz
  | algebraMap r =>
    intro z hz
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, PureShimura.L.matrixIdentity_13, LinearMap.map_smul_of_tower,
      ← PureShimura.L.matrixIdentity_13, smul_mul_assoc, hz, smul_zero]
  | add x y _ _ hx hy =>
    intro z hz; rw [add_mulVec, PureShimura.L.addIdentity_2, add_mul, hx z hz, hy z hz, add_zero]
  | mul x y _ _ hx hy =>
    intro z hz; rw [← mulVec_mulVec]; exact hx _ (hy z hz)

theorem subringInProof_272 {RangeStepCondition_2 C : ℕ} (hg : SubringAdjoinCondition L l β RangeStepCondition_2 c) {k : SubsemiringDepSubringCondition n l} (hk : k ∈ d.P C) (y : MatrixMvPolynomialCondition n ℚ_[l])
    (hy : ad L ℚ_[l] y * d.e = 0) (hb : subringInProof (subIffIdeal l) 1 ((k * t)⁻¹.1 *ᵥ y)) :
    subringInProof (subIffIdeal l) ((l : ℝ) ^ β) (d.t₀⁻¹.1 *ᵥ y) := by
  obtain ⟨hMulNonneg, hMemUnitsIff_3, -, hMemUnitsIff_5⟩ := kMemMvPolynomial_2 d hk
  obtain ⟨hKMembership_2, hk1Impl, -⟩ := gMemMatrix hMulNonneg
  obtain ⟨⟨hLinearMapEqInfEqRight, hCenIdentity⟩, -, -⟩ := cenIdentity_3 hKMembership_2
  have hce := mulIdentity_404 hMemUnitsIff_3
  have castHomIdentity : d.e * k.1 = k.1 * d.e := hce.1 _ (by simp)
  have hMulEqCommute : d.e * k⁻¹.1 = k⁻¹.1 * d.e := hce.2 _ (by simp)
  have hx1 : k.1 *ᵥ (d.x - d.e *ᵥ d.x) = d.x - d.e *ᵥ d.x := (submonoidMemUnitsIffEq hMemUnitsIff_5).1
  have hPowEqPowAdd : ∀ z, ad L ℚ_[l] z * d.e = 0 → ad L ℚ_[l] (k.1 *ᵥ z) * d.e = 0 := fun z hz => by
    rw [hLinearMapEqInfEqRight.singleIdentity_3 (Units.mul_inv k) z, mul_assoc, ← hMulEqCommute, ← mul_assoc, mul_assoc k.1, hz]; simp
  have hMulIdentity_528 : ad L ℚ_[l] (k⁻¹.1 *ᵥ y) * d.e = 0 := by
    rw [hCenIdentity.singleIdentity_3 (Units.inv_mul k) y, mul_assoc, ← castHomIdentity, ← mul_assoc, mul_assoc k⁻¹.1, hy]; simp
  have complexInProof_8 : ∀ i z, ad L ℚ_[l] z * d.e = 0 → z ∈ wt L d.x i → k.1 *ᵥ z ∈ wt L d.x i := fun i z hz hzi => by
    rw [iffEndMemEigenspaceIff_4] at *
    have hsplit : ad L ℚ_[l] d.x = ad L ℚ_[l] (d.x - d.e *ᵥ d.x) + ad L ℚ_[l] (d.e *ᵥ d.x) := by
      rw [← PureShimura.L.addIdentity_2, sub_add_cancel]
    have hc1 : k.1 * ad L ℚ_[l] (d.x - d.e *ᵥ d.x) = ad L ℚ_[l] (d.x - d.e *ᵥ d.x) * k.1 := by
      rw [hLinearMapEqInfEqRight, hx1]
    rw [hsplit, add_mulVec, valueEqZero_1189 d (hPowEqPowAdd z hz), add_zero, mulVec_mulVec, ← hc1, ← mulVec_mulVec,
      PureShimura.L.subIdentity, sub_mulVec, valueEqZero_1189 d hz, sub_zero, hzi, mulVec_smul]
  obtain ⟨π, hπ⟩ := existsAdjoinMatrix d hg
  have hs := mEqIcc d π (fun i j y hy => (hπ i).2.2 j y hy)
  have h1 : (1 : FlipCondition n ℚ_[l]) = ∑ i ∈ Finset.Icc (-2 : ℤ) 2, (1 : ℚ_[l]) • π i :=
    hs (fun _ => 1) (fun j y _ => by rw [one_mulVec, one_smul])
  have hDvdNegIdentity : ∀ i z, π i *ᵥ z ∈ wt L d.x i := fun i z => by
    have : ad L ℚ_[l] d.x * π i = (i : ℚ_[l]) • π i := aEqB_67 d.ty.1.cardIdentityEqZero.2.1 fun j _ y hy => by
      rw [← mulVec_mulVec, smul_mulVec]
      by_cases hji : j = i
      · subst hji; rw [(hπ j).2.2 j y hy |>.1 rfl]; exact (iffEndMemEigenspaceIff_4.1 hy)
      · rw [((hπ i).2.2 j y hy).2 hji, mulVec_zero, smul_zero]
    rw [iffEndMemEigenspaceIff_4, mulVec_mulVec, this, smul_mulVec]
  have hcomm : ∀ z, ad L ℚ_[l] z * d.e = 0 → d.t₀⁻¹.1 *ᵥ (k.1 *ᵥ z) = k.1 *ᵥ (d.t₀⁻¹.1 *ᵥ z) := fun z hz => by
    have hz' : z = ∑ i ∈ Finset.Icc (-2 : ℤ) 2, π i *ᵥ z := by
      conv_lhs => rw [← one_mulVec z, h1]
      rw [Matrix.sum_mulVec]; simp only [one_smul]
    rw [hz', Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [powIdentity_260 d (complexInProof_8 i _ (mulEqZero_53 d (hπ i).1 z hz) (hDvdNegIdentity i z)), powIdentity_260 d (hDvdNegIdentity i z), mulVec_smul]
  have hm := d.valuationLePow.2.2.2.1
  have heq : d.t₀⁻¹.1 *ᵥ (k⁻¹.1 *ᵥ y) = (d.t₀⁻¹ * t).1 *ᵥ ((k * t)⁻¹.1 *ᵥ y) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
    congr 2; group
  have hy' : y = k.1 *ᵥ (k⁻¹.1 *ᵥ y) := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  rw [hy', hcomm _ hMulIdentity_528, heq]
  have := hk1Impl.inlIdentity (hm.inlIdentity hb (by positivity) zero_le_one) zero_le_one (by positivity)
  simpa using this

end memUnitsIff

section memUnitsIff_3
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)

theorem matrixInProof_581 {r : ℝ} {A B' : FlipCondition n ℚ_[l]} (ha : matrixInProof_25 (subIffIdeal l) r A) (hb : matrixInProof_25 (subIffIdeal l) r B') : matrixInProof_25 (subIffIdeal l) r (A - B') :=
  fun i => subringInProof_220 (ha i) (hb i)

variable (L) in
def SubringCondition_32 (h' y : MatrixMvPolynomialCondition n ℚ_[l]) (s e : ℝ) : Prop := ∃ z ∈ lo L h' 0, subringInProof (subIffIdeal l) s z ∧ subringInProof (subIffIdeal l) e (y - z)

theorem subringCondition_37 {h' : MatrixMvPolynomialCondition n ℚ_[l]} {g : SubsemiringDepSubringCondition n l} {r ρ s e : ℝ} {y : MatrixMvPolynomialCondition n ℚ_[l]} (hg : g ∈ intermediateFieldAlgebraicClosure L (subIffIdeal l) h' r)
    (hg1 : matrixInProof_25 (subIffIdeal l) 1 g.1) (hr : |r| ≤ ρ) (hs : 0 ≤ s) (he : ρ * s ≤ e) (h : SubringCondition_32 L h' y s e) :
    SubringCondition_32 L h' (g.1 *ᵥ y) s e := by
  obtain ⟨z, hz, hzs, hyz⟩ := h
  obtain ⟨z', hz', hAlgebraicClosurePush, hgzImpl⟩ := subringInProof_182 hg 0 z hz s hs hzs
  have he0 : 0 ≤ e := le_trans (mul_nonneg ((abs_nonneg r).trans hr) hs) he
  refine ⟨z', hz', hAlgebraicClosurePush, ?_⟩
  have : g.1 *ᵥ y - z' = g.1 *ᵥ (y - z) + (g.1 *ᵥ z - z') := by rw [mulVec_sub]; abel
  rw [this]
  refine subringInProof.add ?_ (subringInProof_197 hgzImpl ((mul_le_mul_of_nonneg_right hr hs).trans he))
  simpa using hg1.inlIdentity hyz zero_le_one he0

theorem subringCondition_48 {h' : MatrixMvPolynomialCondition n ℚ_[l]} {M : FlipCondition n ℚ_[l]} {b s e : ℝ} {y : MatrixMvPolynomialCondition n ℚ_[l]}
    (hM : M * ad L ℚ_[l] h' = ad L ℚ_[l] h' * M) (hMb : matrixInProof_25 (subIffIdeal l) b M) (hb : 0 ≤ b) (hs : 0 ≤ s) (he : 0 ≤ e)
    (h : SubringCondition_32 L h' y s e) : SubringCondition_32 L h' (M *ᵥ y) (b * s) (b * e) := by
  obtain ⟨z, hz, hzs, hyz⟩ := h
  exact ⟨M *ᵥ z, comapMulVecLinMem_2 hM 0 hz, hMb.inlIdentity hzs hb hs, by rw [← mulVec_sub]; exact hMb.inlIdentity hyz hb he⟩

theorem matrixSubring_13 {RangeStepCondition_2 C : ℕ} (hg : SubringAdjoinCondition L l β RangeStepCondition_2 c) {k k' κ : SubsemiringDepSubringCondition n l} (hk : k ∈ d.P C) (hk' : k' ∈ d.P C)
    (hκ : κ ∈ d.K') :
    Bd (subIffIdeal l) (((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * RangeStepCondition_2 + 3)) ((k * t) * κ * (k' * t)⁻¹) ∧
    matrixInProof_25 (subIffIdeal l) (((l : ℝ) ^ β) ^ 3) (((k * t) * κ * (k' * t)⁻¹).1 * (1 - d.e₁)) ∧
    ∀ y ∈ lo L d.h' 0, subringInProof (subIffIdeal l) 1 y → ∃ y' ∈ lo L d.h' 0,
      subringInProof (subIffIdeal l) (((l : ℝ) ^ β) ^ 3 / (l : ℝ) ^ a) (((k * t) * κ * (k' * t)⁻¹).1 *ᵥ y - y') := by
  set g := (k * t) * κ * (k' * t)⁻¹ with hgdef
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := powBoundInProof_255 β
  have hb0Impl : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  obtain ⟨hMulNonneg, -, hkp, -⟩ := kMemMvPolynomial_2 d hk
  obtain ⟨hAddEqHk_2, -, hHk, -⟩ := kMemMvPolynomial_2 d hk'
  obtain ⟨hNNRealIdentity_3, hMem_37⟩ := mvPolynomialMembership_63 d hκ
  obtain ⟨hKMembership_2, hk1Impl, hki⟩ := gMemMatrix hMulNonneg
  obtain ⟨hHkIdentity_4, hPowBound_102, hMemUnitsIff_4⟩ := gMemMatrix hAddEqHk_2
  obtain ⟨hMaxBoundIdentity, hOneStrictBound_3, hInvNonnegIdentity_4⟩ := gMemMatrix hNNRealIdentity_3
  obtain ⟨realInProof_49, intermediateFieldAdjoin_53⟩ := subgroupMemInfMem d
  obtain ⟨⟨hHt, hCenIdentity_3⟩, htc, hCenIdentity_4⟩ := cenIdentity_3 realInProof_49
  have realInProof_40 := (cenIdentity_3 hKMembership_2).2
  have hPowIdentity_194 := (cenIdentity_3 hHkIdentity_4).2
  have hContentIdentity := (cenIdentity_3 hMaxBoundIdentity).2
  have ce : ∀ {M : FlipCondition n ℚ_[l]}, (∀ z ∈ cenImpl L ℚ_[l], z * M = M * z) → Commute d.e₁ M := fun h => h _ d.cut.1
  have hMulEqCut : d.e₁ * ad L ℚ_[l] d.x = ad L ℚ_[l] d.x * d.e₁ := d.cut.1 d.x
  have hCommuteIdentity_8 := commuteInProof_28 d hMulEqCut
  have hMulEqUnits : (d.t₀⁻¹ * t).1 = d.t₀⁻¹.1 * t.1 := Units.val_mul _ _
  have hMulEqRoot : (d.t₀⁻¹ * t)⁻¹.1 = t⁻¹.1 * d.t₀.1 := by rw [_root_.mul_inv_rev, inv_inv, Units.val_mul]
  have ht : t.1 = d.t₀.1 * (d.t₀⁻¹ * t).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have subgroupEquiv_3 : Commute d.e₁ (d.t₀⁻¹ * t).1 := by rw [hMulEqUnits]; exact hCommuteIdentity_8.2.symm.mul_right (ce htc)
  have hCommuteEqMulRight : Commute d.e₁ (d.t₀⁻¹ * t)⁻¹.1 := by rw [hMulEqRoot]; exact (ce hCenIdentity_4).mul_right hCommuteIdentity_8.1.symm
  have hm := d.valuationLePow.2.2.2.1
  have hmi := d.valuationLePow.2.2.2.2
  have hMaxIdentity_16 := matrixInProof_768 d hg
  have htbImpl : matrixInProof_25 (subIffIdeal l) (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ RangeStepCondition_2 * (l : ℝ) ^ β) t.1 := by
    rw [ht]; exact hMaxIdentity_16.1.mul hm (by positivity) hb0Impl
  have hMatrixEqBy_33 : matrixInProof_25 (subIffIdeal l) ((l : ℝ) ^ β * (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ RangeStepCondition_2)) t⁻¹.1 := by
    rw [hti]; exact hmi.mul hMaxIdentity_16.2 hb0Impl (by positivity)
  have hg1 : g.1 = k.1 * t.1 * κ.1 * (t⁻¹.1 * k'⁻¹.1) := by rw [hgdef]; simp only [_root_.mul_inv_rev, Units.val_mul]
  have hPlaceIdentity_4 : g⁻¹.1 = k'.1 * t.1 * κ⁻¹.1 * (t⁻¹.1 * k⁻¹.1) := by
    rw [hgdef]; simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
  have LieSubmoduleCondition : ∀ {P Q R S U : FlipCondition n ℚ_[l]} {X Y : ℝ}, 0 ≤ X → 0 ≤ Y → matrixInProof_25 (subIffIdeal l) 1 P → matrixInProof_25 (subIffIdeal l) X Q →
      matrixInProof_25 (subIffIdeal l) 1 R → matrixInProof_25 (subIffIdeal l) Y S → matrixInProof_25 (subIffIdeal l) 1 U → matrixInProof_25 (subIffIdeal l) (X * Y) (P * Q * R * (S * U)) :=
    fun hX hY hP hQ hR hS hU => by
      simpa using ((hP.mul hQ zero_le_one hX).mul hR (mul_nonneg zero_le_one hX) zero_le_one).mul
        (hS.mul hU hY zero_le_one) (mul_nonneg (mul_nonneg zero_le_one hX) zero_le_one) (mul_nonneg hY zero_le_one)
  have hXY : ((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ RangeStepCondition_2 * (l : ℝ) ^ β * ((l : ℝ) ^ β * (((l : ℝ) ^ a) ^ 2 *
      ((l : ℝ) ^ β) ^ RangeStepCondition_2)) ≤ ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * RangeStepCondition_2 + 3) := by
    have : ((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ RangeStepCondition_2 * (l : ℝ) ^ β * ((l : ℝ) ^ β * (((l : ℝ) ^ a) ^ 2 *
      ((l : ℝ) ^ β) ^ RangeStepCondition_2)) = ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * RangeStepCondition_2 + 2) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
  have hEcImpl : ∀ {M : FlipCondition n ℚ_[l]}, Commute d.e₁ M → Commute (1 - d.e₁) M := fun h => (Commute.one_left _).sub_left h
  have hY : Commute (1 - d.e₁) ((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1 * k'⁻¹.1) :=
    hEcImpl (((subgroupEquiv_3.mul_right (ce hContentIdentity.1)).mul_right hCommuteEqMulRight).mul_right (ce hPowIdentity_194.2))
  have h1 : d.t₀⁻¹.1 * (k'⁻¹.1 * (1 - d.e₁)) = k'⁻¹.1 * (1 - d.e₁) := by
    rw [← (hEcImpl (ce hPowIdentity_194.2)).eq, ← mul_assoc, (mulIdentity_407 d).2]
  have hE : g.1 * (1 - d.e₁) = k.1 * ((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1) * (k'⁻¹.1 * (1 - d.e₁)) := by
    calc _ = k.1 * (d.t₀.1 * (((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1 * k'⁻¹.1) * (1 - d.e₁))) := by
          rw [hg1, ht, hti]; simp only [mul_assoc]; rw [h1]
      _ = k.1 * (((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1 * k'⁻¹.1) * (1 - d.e₁)) := by
          rw [← hY.eq, ← mul_assoc d.t₀.1, (mulIdentity_407 d).1]
      _ = _ := by simp only [mul_assoc]
  have hEb : matrixInProof_25 (subIffIdeal l) ((l : ℝ) ^ β) (1 - d.e₁) := matrixInProof_581 (matrixInProof_382 matrixMatrix_2 hb1) d.valuationLePow.2.2.1
  have hMatrixIdentity_171 : matrixInProof_25 (subIffIdeal l) ((l : ℝ) ^ β * 1 * (l : ℝ) ^ β) ((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1) :=
    (hm.mul hOneStrictBound_3 hb0Impl zero_le_one).mul hmi (by positivity) hb0Impl
  have hMatrixEqZeroLeOne : matrixInProof_25 (subIffIdeal l) (1 * (l : ℝ) ^ β) (k'⁻¹.1 * (1 - d.e₁)) := hMemUnitsIff_4.mul hEb zero_le_one hb0Impl
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hg1]; exact matrixInProof_382 (LieSubmoduleCondition (by positivity) (by positivity) hk1Impl htbImpl hOneStrictBound_3 hMatrixEqBy_33 hMemUnitsIff_4) hXY
  · rw [hPlaceIdentity_4]; exact matrixInProof_382 (LieSubmoduleCondition (by positivity) (by positivity) hPowBound_102 htbImpl hInvNonnegIdentity_4 hMatrixEqBy_33 hki) hXY
  · rw [hE]
    exact matrixInProof_382 ((hk1Impl.mul hMatrixIdentity_171 zero_le_one (by positivity)).mul hMatrixEqZeroLeOne (by positivity) (by positivity))
      (le_of_eq (by ring))
  · intro y hy hy1
    have hAlgebraMapNeZero : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
    have hr1 : |((l : ℝ) ^ a)⁻¹| ≤ ((l : ℝ) ^ a)⁻¹ := le_of_eq (abs_of_pos (inv_pos.2 (pow_pos hAlgebraMapNeZero _)))
    have hr2Impl : |((l : ℝ) ^ (a + C * β))⁻¹| ≤ ((l : ℝ) ^ a)⁻¹ := by
      rw [abs_of_pos (inv_pos.2 (pow_pos hAlgebraMapNeZero _))]; exact inv_anti₀ (pow_pos hAlgebraMapNeZero _) (pow_le_pow_right₀ lBound_9 (by omega))
    have hw0 : ∀ u : MatrixMvPolynomialCondition n ℚ_[l], d.e₁ *ᵥ u ∈ lo L d.h' 0 := fun u =>
      yMembership_14 le_rfl (by rw [iffEndMemEigenspaceIff_4, mulVec_mulVec, mulEqZero_49 d, zero_mulVec]; simp)
    have hz0Impl : (1 - d.e₁) *ᵥ y ∈ lo L d.h' 0 := by
      rw [sub_mulVec, one_mulVec]; exact Submodule.sub_mem _ hy (hw0 y)
    have hSubringEqInlIdentity : subringInProof (subIffIdeal l) ((l : ℝ) ^ β * 1) ((1 - d.e₁) *ᵥ y) := hEb.inlIdentity hy1 hb0Impl zero_le_one
    have s0 : SubringCondition_32 L d.h' ((1 - d.e₁) *ᵥ y) ((l : ℝ) ^ β) (((l : ℝ) ^ a)⁻¹ * (l : ℝ) ^ β) :=
      ⟨_, hz0Impl, by simpa using hSubringEqInlIdentity, by rw [sub_self]; exact subringInProof_274 (by positivity)⟩
    have hCommuteIdentity_3 : Commute t.1 (ad L ℚ_[l] d.h') := by show _ = _; rw [hHt, intermediateFieldAdjoin_53]
    have hPolynomialIdentity_8 : t⁻¹.1 *ᵥ d.h' = d.h' := by
      conv_lhs => rw [← intermediateFieldAdjoin_53]
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    have hCommuteIdentity_5 : Commute t⁻¹.1 (ad L ℚ_[l] d.h') := by show _ = _; rw [hCenIdentity_3, hPolynomialIdentity_8]
    have hCommuteIdentity_6 := commuteInProof_28 d (M := ad L ℚ_[l] d.h') (mulIdentity_842 d).symm
    have hCommuteEqMulLeft : Commute (d.t₀⁻¹ * t).1 (ad L ℚ_[l] d.h') := by rw [hMulEqUnits]; exact hCommuteIdentity_6.2.mul_left hCommuteIdentity_3
    have hCommuteEqMulLeft_2 : Commute (d.t₀⁻¹ * t)⁻¹.1 (ad L ℚ_[l] d.h') := by rw [hMulEqRoot]; exact hCommuteIdentity_5.mul_left hCommuteIdentity_6.1
    have s1 := subringCondition_37 (Subgroup.inv_mem _ hHk) hMemUnitsIff_4 hr2Impl hb0Impl le_rfl s0
    have s2 := subringCondition_48 hCommuteEqMulLeft_2.eq hmi hb0Impl hb0Impl (by positivity) s1
    have s3Impl := subringCondition_37 hMem_37 hOneStrictBound_3 hr1 (by positivity) (le_of_eq (by ring)) s2
    have s4Impl := subringCondition_48 hCommuteEqMulLeft.eq hm hb0Impl (by positivity) (by positivity) s3Impl
    have cardGt := subringCondition_37 hkp hk1Impl hr2Impl (by positivity) (le_of_eq (by ring)) s4Impl
    obtain ⟨z, hz, -, hwz⟩ := cardGt
    have hw : k.1 *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ (κ.1 *ᵥ ((d.t₀⁻¹ * t)⁻¹.1 *ᵥ (k'⁻¹.1 *ᵥ ((1 - d.e₁) *ᵥ y))))) =
        (g.1 * (1 - d.e₁)) *ᵥ y := by rw [hE]; simp only [mulVec_mulVec, mul_assoc]
    have expSym : Commute d.e₁ g.1 := by
      rw [hg1]
      exact (((ce realInProof_40.1).mul_right (ce htc)).mul_right (ce hContentIdentity.1)).mul_right ((ce hCenIdentity_4).mul_right (ce hPowIdentity_194.2))
    refine ⟨g.1 *ᵥ (d.e₁ *ᵥ y) + z, Submodule.add_mem _ ?_ hz, ?_⟩
    · rw [mulVec_mulVec, ← expSym.eq, ← mulVec_mulVec]; exact hw0 _
    · have : g.1 *ᵥ y - (g.1 *ᵥ (d.e₁ *ᵥ y) + z) = (g.1 * (1 - d.e₁)) *ᵥ y - z := by
        rw [← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub]; abel
      rw [this, ← hw]
      exact subringInProof_197 hwz (le_of_eq (by ring))

end memUnitsIff_3

theorem powBoundInProof_560 (hG : FinrankValuationConditionCondition) : MvPolynomialSubgroupCondition := by
  intro c
  obtain ⟨RangeStepCondition_2, inclInProof_2⟩ := hG c
  refine ⟨0, fun C _ => ⟨2 * RangeStepCondition_2 + 3, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hg : SubringAdjoinCondition L l β RangeStepCondition_2 c := inclInProof_2 n L ℚ_[l] (subIffIdeal l) _ d.ok.1
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := powBoundInProof_255 β
  have e1 : (l : ℝ) ^ (4 * a + (2 * RangeStepCondition_2 + 3) * β) = ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * RangeStepCondition_2 + 3) := by
    rw [pow_add, pow_mul', pow_mul']
  have e2 : (l : ℝ) ^ ((2 * RangeStepCondition_2 + 3) * β) = ((l : ℝ) ^ β) ^ (2 * RangeStepCondition_2 + 3) := by rw [pow_mul']
  intro k hk
  refine ⟨fun k' hk' κ hκ => ?_, fun y hy hb => ?_⟩
  · try intro g
    obtain ⟨h1, h2, h3⟩ := matrixSubring_13 d hg hk hk' hκ
    refine ⟨by rw [e1]; exact h1, by rw [e2]; exact matrixInProof_382 h2 (pow_le_pow_right₀ hb1 (by omega)),
      fun y hy hy1 => ?_⟩
    obtain ⟨y', hy', h⟩ := h3 y hy hy1
    refine ⟨y', hy', subringInProof_197 h ?_⟩
    rw [e2]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
  · rw [e2]; exact subringInProof_197 (subringInProof_272 d hg hk y hy hb) (le_self_pow₀ hb1 (by omega))

end PureShimura.AdicIndexBounds
