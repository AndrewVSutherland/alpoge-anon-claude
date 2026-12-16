import P.MixedShimuraVarieties.JacobiForms.SurjectiveDenSubgroupCondition

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.JacobiForms
open Matrix Complex SiegelModularVarieties
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r n : ℕ}

namespace U
def ringHomEqSupport {R : Type} [Field R] (a : R) (w : Fin n → R) : subalgebraInProof_3 (n + 1) R := diagonal (Fin.cons a fun j => 2 * w j)
section
variable {R : Type} [Field R]
theorem isSymmInProof_13 (a : R) (w : Fin n → R) : (ringHomEqSupport a w).IsSymm := isSymm_diagonal _
theorem totalDegreeLeA (a a' : R) (w w' : Fin n → R) : ringHomEqSupport a w + ringHomEqSupport a' w' = ringHomEqSupport (a + a') (w + w') := by
  rw [ringHomEqSupport, ringHomEqSupport, ringHomEqSupport, diagonal_add]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_add]
theorem starIdentity_5 (t a : R) (w : Fin n → R) : t • ringHomEqSupport a w = ringHomEqSupport (t * a) (t • w) := by
  rw [ringHomEqSupport, ringHomEqSupport, ← diagonal_smul]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_left_comm]
theorem singleIdentity_73 (t : R) : t • (single 0 0 1 : subalgebraInProof_3 (n + 1) R) = ringHomEqSupport t 0 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [ringHomEqSupport, diagonal_apply, Matrix.single_apply, (Fin.succ_ne_zero _).symm]
theorem mapMatrixIdentity_11 {S : Type} [Field S] (f : R →+* S) (a : R) (w : Fin n → R) :
    (ringHomEqSupport a w).map f = ringHomEqSupport (f a) fun j => f (w j) := by
  rw [ringHomEqSupport, ringHomEqSupport, diagonal_map (map_zero f)]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [map_ofNat]
theorem valueEqZero_755 (a : R) (w : Fin n → R) {i j} (h : i ≠ j) : ringHomEqSupport a w i j = 0 := diagonal_apply_ne _ h
theorem sEqSucc [CharZero R] {s : subalgebraInProof_3 (n + 1) R} (h : ∀ i j, i ≠ j → s i j = 0) :
    s = ringHomEqSupport (s 0 0) fun j => s j.succ j.succ / 2 := by
  ext i j
  by_cases e : i = j
  · subst e
    rw [ringHomEqSupport, diagonal_apply_eq]
    refine Fin.cases rfl (fun i => ?_) i
    rw [Fin.cons_succ, mul_div_cancel₀ _ two_ne_zero]
  · rw [h i j e, valueEqZero_755 _ _ e]
theorem vIdentity_37 {ι : Type} {v : Matrix ι (Fin (n + 1)) R} (h : ∀ i (j : Fin n), v i j.succ = 0) : v = comapIffValuation n fun i => v i 0 := by
  ext i j
  exact Fin.cases rfl (fun j => h i j) j
theorem existsMatrixMulAssoc (p q : idealMvPowerSeries_2 g → R) : ∃ t, bkImpl (comapIffValuation n p) (comapIffValuation n q) = ringHomEqSupport t 0 :=
  ⟨q ⬝ᵥ J (Fin g) R *ᵥ p - p ⬝ᵥ J (Fin g) R *ᵥ q, by
    rw [bkImpl, Matrix.mul_assoc, Matrix.mul_assoc, mulIdentity_174 (J (Fin g) R) p, mulIdentity_174 (J (Fin g) R) q, mulEqSingle, mulEqSingle, ← sub_smul,
      singleIdentity_73]⟩
variable (R) in
def matrixInProof_582 (ι : Type) (n : ℕ) : (ι → R) →ₗ[R] Matrix ι (Fin (n + 1)) R where
  toFun := comapIffValuation n
  map_add' := addIdentity_178
  map_smul' t p := by
    ext i j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [comapIffValuation]
variable (R) in
def finrankStrictBound (n : ℕ) : (Fin n → R) →ₗ[R] subalgebraInProof_3 (n + 1) R where
  toFun := ringHomEqSupport 0
  map_add' w w' := by rw [totalDegreeLeA, add_zero]
  map_smul' t w := by rw [starIdentity_5, mul_zero]; rfl
theorem submoduleIff_77 {L : Submodule R (Fin n → R)} {s : subalgebraInProof_3 (n + 1) R} :
    s ∈ Submodule.span R {(single 0 0 1 : subalgebraInProof_3 (n + 1) R)} ⊔ L.map (finrankStrictBound R n) ↔ ∃ w ∈ L, ∃ a, s = ringHomEqSupport a w := by
  have k : ∀ (a : R) (w : Fin n → R), a • (single 0 0 1 : subalgebraInProof_3 (n + 1) R) + finrankStrictBound R n w = ringHomEqSupport a w := fun a w => by
    rw [singleIdentity_73]
    exact (totalDegreeLeA a 0 0 w).trans (by rw [add_zero, zero_add])
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨_, h, _, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨w, hw, a, k a w⟩
  · rintro ⟨w, hw, a, rfl⟩
    exact ⟨_, Submodule.mem_span_singleton.2 ⟨a, rfl⟩, _, ⟨w, hw, rfl⟩, k a w⟩
variable [CharZero R] {μ ν : Type}
theorem submoduleMatrixSubmodule_2 (s : Set (Matrix μ ν ℚ)) :
    submoduleMatrix_6 R (Submodule.span ℚ s) = Submodule.span R ((fun A => A.map (Rat.cast : ℚ → R)) '' s) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  rintro _ ⟨A, hA, rfl⟩
  show A.map (Rat.cast : ℚ → R) ∈ Submodule.span R _
  induction hA using Submodule.span_induction with
  | mem A h => exact Submodule.subset_span ⟨A, h, rfl⟩
  | zero => rw [Matrix.map_zero _ Rat.cast_zero]; exact zero_mem _
  | add A B _ _ a b => rw [Matrix.map_add _ Rat.cast_add]; exact add_mem a b
  | smul q A _ a =>
    rw [show (q • A).map (Rat.cast : ℚ → R) = (q : R) • A.map (Rat.cast : ℚ → R) by ext i j; simp]
    exact Submodule.smul_mem _ _ a
theorem submoduleMatrixBound_4 (U V : Submodule ℚ (Matrix μ ν ℚ)) : submoduleMatrix_6 R (U ⊔ V) = submoduleMatrix_6 R U ⊔ submoduleMatrix_6 R V := by
  rw [show U ⊔ V = Submodule.span ℚ ((U : Set _) ∪ V) by rw [Submodule.span_union, U.span_eq, V.span_eq], submoduleMatrixSubmodule_2,
    Set.image_union, Submodule.span_union]
  rfl
omit [CharZero R] in
theorem nMembership {ι : Type} (f : (ι → ℚ) →ₗ[ℚ] Matrix μ ν ℚ) (f' : (ι → R) →ₗ[R] Matrix μ ν R)
    (h : ∀ b, (f b).map (Rat.cast : ℚ → R) = f' fun i => (b i : R)) (B : Submodule ℚ (ι → ℚ)) :
    submoduleMatrix_6 R (B.map f) = (submoduleInProof_88 R (B : Set (ι → ℚ))).map f' := by
  rw [submoduleMatrix_6, submoduleInProof_88, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun b _ => h b)
theorem submoduleMatrixEqSubmodule : submoduleMatrix_6 R (subInProof_14 n) = Submodule.span R {(single 0 0 1 : subalgebraInProof_3 (n + 1) R)} := by
  rw [subInProof_14, submoduleMatrixSubmodule_2, Set.image_singleton]
  congr 2
  ext i j
  simp only [Matrix.map_apply, Matrix.single_apply]
  split_ifs <;> simp
omit [CharZero R] in
theorem submoduleEqTop_2 {ι : Type} [Fintype ι] (x : ι → R) : x ∈ submoduleInProof_88 R ((⊤ : Submodule ℚ (ι → ℚ)) : Set (ι → ℚ)) := by
  classical
  rw [pi_eq_sum_univ x]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun j => if i = j then 1 else 0, trivial, funext fun j => ?_⟩)
  by_cases e : i = j <;> simp [e]
end
def subInProof_13 (L : Submodule ℚ (Fin n → ℚ)) : Sub (n + 1) := subInProof_14 n ⊔ L.map (finrankStrictBound ℚ n)
theorem iffSubmoduleIffSubmodule {L : Submodule ℚ (Fin n → ℚ)} {s} : s ∈ subInProof_13 L ↔ ∃ w ∈ L, ∃ a, s = ringHomEqSupport a w := submoduleIff_77
theorem iffSubmoduleMatrixSubmodule {L : Submodule ℚ (Fin n → ℚ)} {s} :
    s ∈ submoduleMatrix_6 ℂ (subInProof_13 L) ↔ ∃ w ∈ submoduleInProof_88 ℂ (L : Set (Fin n → ℚ)), ∃ a, s = ringHomEqSupport a w := by
  rw [subInProof_13, submoduleMatrixBound_4, submoduleMatrixEqSubmodule, nMembership (finrankStrictBound ℚ n) (finrankStrictBound ℂ n) fun b =>
    (mapMatrixIdentity_11 (Rat.castHom ℂ) 0 b).trans (congrArg (fun a => ringHomEqSupport a fun j => (b j : ℂ)) Rat.cast_zero)]
  exact submoduleIff_77
theorem vIdentity_39 {B : Submodule ℚ (idealMvPowerSeries_2 g → ℚ)} {v} :
    v ∈ submoduleMatrix_6 ℝ (B.map (matrixInProof_582 ℚ (idealMvPowerSeries_2 g) n)) ↔ ∃ x ∈ submoduleInProof_88 ℝ (B : Set (idealMvPowerSeries_2 g → ℚ)), comapIffValuation n x = v := by
  rw [nMembership (matrixInProof_582 ℚ (idealMvPowerSeries_2 g) n) (matrixInProof_582 ℝ (idealMvPowerSeries_2 g) n) fun b => inrFIffSingleGt _ Rat.cast_zero b]
  rfl
theorem triImpl {𝔥 : Lie g} (h : MatrixMatrixCondition 𝔥) {B : Submodule ℚ (idealMvPowerSeries_2 g → ℚ)} (hB : ∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B)
    (L : Submodule ℚ (Fin n → ℚ)) : ConstVarSaturationData 𝔥 (B.map (matrixInProof_582 ℚ (idealMvPowerSeries_2 g) n)) (subInProof_13 L) := by
  refine ⟨h, fun S hS => ?_, ?_, ?_⟩
  · obtain ⟨w, -, a, rfl⟩ := iffSubmoduleIffSubmodule.1 hS
    exact isSymmInProof_13 a w
  · rintro a ha _ ⟨b, hb, rfl⟩
    exact ⟨_, hB a ha b hb, (mulIdentity_174 a b).symm⟩
  · rintro _ ⟨b, -, rfl⟩ _ ⟨b', -, rfl⟩
    exact iffSubmoduleIffSubmodule.2 ⟨0, zero_mem L, existsMatrixMulAssoc b b'⟩
theorem matrixEqAdd_16 : Module.finrank ℚ ((⊤ : Submodule ℚ (idealMvPowerSeries_2 g → ℚ)).map (matrixInProof_582 ℚ (idealMvPowerSeries_2 g) n)) = g + g := by
  rw [Submodule.map_top, LinearMap.finrank_range_of_inj (f := matrixInProof_582 ℚ (idealMvPowerSeries_2 g) n)
    fun p q e => funext fun i => congrFun (congrFun e i) 0]
  simp
theorem addIdentity_512 : Module.finrank ℚ (subInProof_13 (⊤ : Submodule ℚ (Fin n → ℚ))) = n + 1 := by
  have : subInProof_13 (⊤ : Submodule ℚ (Fin n → ℚ)) = LinearMap.range (diagonalLinearMap (Fin (n + 1)) ℚ ℚ) := by
    ext s
    rw [iffSubmoduleIffSubmodule]
    constructor
    · rintro ⟨w, -, a, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨d, rfl⟩
      exact ⟨_, trivial, _, sEqSucc fun i j e => diagonal_apply_ne d e⟩
  rw [this, LinearMap.finrank_range_of_inj (f := diagonalLinearMap (Fin (n + 1)) ℚ ℚ) fun _ _ e => diagonal_injective e]
  simp
theorem addIdentity_470 (u : Fin n → ℂ) : ∃ k : Fin n → ℤ, logLeNatAbs (fun j => eeImpl (u j)) = ringHomEqSupport 0 u + ringHomEqSupport 0 fun j => (k j : ℂ) := by
  choose k hk using fun j => Complex.exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero (2 * Real.pi * I * u j)))
  refine ⟨k, ?_⟩
  rw [totalDegreeLeA, add_zero, logLeNatAbs, ringHomEqSupport]
  congr 2
  funext j
  have : (Real.pi * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  rw [eeImpl, hk j, div_eq_iff this, Pi.add_apply]
  ring
theorem mulEqPow (o : Option {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}) (s : Pt (n + 1)) (k : Fin n → ℤ) :
    ex ((fun j => (inlIdentity o j : ℂ)) ⬝ᵥ (s + ringHomEqSupport 0 fun j => (k j : ℂ)) *ᵥ (fun j => (inlIdentity o j : ℂ)) / 2) =
      ex ((fun j => (inlIdentity o j : ℂ)) ⬝ᵥ s *ᵥ (fun j => (inlIdentity o j : ℂ)) / 2) := by
  obtain ⟨m, hm⟩ : ∃ m : Fin (n + 1) → ℤ, (fun j => (inlIdentity o j : ℂ)) = fun j => (m j : ℂ) := by
    cases o with
    | none => exact ⟨0, funext fun j => by simp [inlIdentity]⟩
    | some p =>
      refine ⟨fun j => if j = p.1.1 ∨ j = p.1.2 then 1 else 0, funext fun j => ?_⟩
      by_cases e : j = p.1.1 ∨ j = p.1.2 <;> simp [inlIdentity, e]
  rw [hm]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨∑ j, m j.succ * k j * m j.succ, ?_⟩
  have : (fun j => (m j : ℂ)) ⬝ᵥ (ringHomEqSupport 0 fun j => (k j : ℂ)) *ᵥ (fun j => (m j : ℂ)) =
      2 * ((∑ j, m j.succ * k j * m j.succ : ℤ) : ℂ) := by
    simp only [ringHomEqSupport, dotProduct, mulVec_diagonal, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Int.cast_sum, Int.cast_mul,
      Finset.mul_sum, zero_mul, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [add_mulVec, dotProduct_add, this]
  ring
end U
end OptimalSubvarieties.JacobiForms
