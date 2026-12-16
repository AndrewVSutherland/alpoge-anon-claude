import Mathlib
import P.IntegralShimuraModels.IntegralLieConnections.RelativeInequalityAt

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections
open Matrix
open matrixInProof_3 (idealEqFinrank)

section
variable {n : ℕ} (L : LieLattice n) {R : Type} [CommRing R]

theorem addIdentity_670 (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem subIdentity_262 (x y : Fin n → R) : ad L R (x - y) = ad L R x - ad L R y := by
  simp [ad, sub_smul, Finset.sum_sub_distrib]

theorem smulSumSmulSmulEq_5 (a : R) (x : Fin n → R) : ad L R (a • x) = a • ad L R x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem sumIdentity_681 (i j a b : Fin n) :
    ∑ k, ((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R) =
      ∑ m, ((L.c i a m : ℤ) : R) * ((L.c j m b : ℤ) : R) - ∑ m, ((L.c j a m : ℤ) : R) * ((L.c i m b : ℤ) : R) := by
  have h := congrFun (congrFun (L.jac i j) a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  rw [← h']

theorem sumIdentity_805 {M : Type} [AddCommMonoid M] (F : Fin n → Fin n → Fin n → M) :
    ∑ k, ∑ i, ∑ j, F k i j = ∑ i, ∑ j, ∑ k, F k i j := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem mulIdentity_879 (z x : Fin n → R) :
    ad L R (ad L R z *ᵥ x) = ad L R z * ad L R x - ad L R x * ad L R z := by
  ext a b
  simp only [ad, Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    mulVec, dotProduct, smul_eq_mul]
  have e1 : ∀ m, (∑ i, z i * ((L.c i a m : ℤ) : R)) * (∑ j, x j * ((L.c j m b : ℤ) : R)) =
      ∑ i, ∑ j, z i * x j * (((L.c i a m : ℤ) : R) * ((L.c j m b : ℤ) : R)) := by
    intro m; rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∀ m, (∑ j, x j * ((L.c j a m : ℤ) : R)) * (∑ i, z i * ((L.c i m b : ℤ) : R)) =
      ∑ i, ∑ j, z i * x j * (((L.c j a m : ℤ) : R) * ((L.c i m b : ℤ) : R)) := by
    intro m; rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e3Impl : ∀ k, (∑ j, (∑ i, z i * ((L.c i k j : ℤ) : R)) * x j) * ((L.c k a b : ℤ) : R) =
      ∑ i, ∑ j, z i * x j * (((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R)) := by
    intro k; simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e1, e2, e3Impl]
  rw [sumIdentity_805 (fun k i j => z i * x j * (((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R))),
    sumIdentity_805 (fun m i j => z i * x j * (((L.c i a m : ℤ) : R) * ((L.c j m b : ℤ) : R))),
    sumIdentity_805 (fun m i j => z i * x j * (((L.c j a m : ℤ) : R) * ((L.c i m b : ℤ) : R))), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, sumIdentity_681]
end

section
variable {n : ℕ} (L : LieLattice n)

theorem valueEqZero_1470 (R : Type) [CommRing R] : ad L R (0 : Fin n → R) = 0 := by simp [ad]

theorem lieExpBound (Z : Fin n → ℂ) (h3 : ad L ℂ Z ^ 3 = 0) : Lie.IsUnitCondition L (Lie.expBound_7 L Z) := by
  unfold Lie.expBound_7
  set D := ad L ℂ Z with hD
  have d3 : D * (D * D) = 0 := by rw [← h3, pow_succ, pow_two, mul_assoc]
  have hMulIdentity_241 : ∀ X : FlipCondition n ℂ, D * (D * (D * X)) = 0 := fun X => by
    rw [← mul_assoc, ← mul_assoc, mul_assoc D D D, d3, zero_mul]
  have hDistEqBy_13 : D * D * D = 0 := by rw [mul_assoc, d3]
  have hvImpl : ∀ y, ad L ℂ (D *ᵥ y) = D * ad L ℂ y - ad L ℂ y * D := fun y => mulIdentity_879 L Z y
  constructor
  · refine ⟨⟨1 + D + (2:ℂ)⁻¹ • D ^ 2, 1 - D + (2:ℂ)⁻¹ • D ^ 2, ?_, ?_⟩, rfl⟩ <;>
    simp only [pow_two, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_assoc, d3, hMulIdentity_241, smul_zero, mul_zero, zero_mul, add_zero] <;> module
  · intro x
    have h0 : ad L ℂ (D *ᵥ (D *ᵥ (D *ᵥ x))) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec, hDistEqBy_13, zero_mulVec, valueEqZero_1470]
    have h1 : ad L ℂ (D *ᵥ (D *ᵥ (D *ᵥ (D *ᵥ x)))) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, hDistEqBy_13, zero_mul, zero_mulVec, valueEqZero_1470]
    rw [hvImpl, hvImpl, hvImpl] at h0
    rw [hvImpl, hvImpl, hvImpl, hvImpl] at h1
    have a3 : D * (D * (ad L ℂ x * D)) = D * (ad L ℂ x * (D * D)) := by
      have e : (3:ℂ) • (D * (ad L ℂ x * (D * D)) - D * (D * (ad L ℂ x * D))) = 0 := by
        rw [← h0]; simp only [mul_sub, sub_mul, mul_assoc, d3, hMulIdentity_241, mul_zero, zero_mul]; module
      rw [smul_eq_zero] at e
      rcases e with e | e
      · norm_num at e
      · exact (sub_eq_zero.mp e).symm
    have mulLePow : D * (D * (ad L ℂ x * (D * D))) = 0 := by
      have e : (6:ℂ) • (D * (D * (ad L ℂ x * (D * D)))) = 0 := by
        rw [← h1]; simp only [mul_sub, sub_mul, mul_assoc, d3, hMulIdentity_241, mul_zero, zero_mul]; module
      rw [smul_eq_zero] at e
      rcases e with e | e
      · norm_num at e
      · exact e
    have mvPolynomialInProof_10 : (1 + D + (2:ℂ)⁻¹ • D ^ 2) *ᵥ x = x + D *ᵥ x + (2:ℂ)⁻¹ • (D *ᵥ (D *ᵥ x)) := by
      rw [add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
    rw [mvPolynomialInProof_10, addIdentity_670, addIdentity_670, smulSumSmulSmulEq_5, hvImpl, hvImpl, hvImpl]
    simp only [pow_two, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_sub, smul_add, mul_assoc, d3, hMulIdentity_241, mulLePow, a3, smul_zero, mul_zero, zero_mul]
    module
end

section
theorem lieInProof_92 {N : ℕ} (L : LieLattice N) {R : Type} [CommRing R] (g : FlipCondition N R) (hg : Lie.IsUnitCondition L g) :
    Lie.IsUnitCondition L g⁻¹ := by
  obtain ⟨hu, hc⟩ := hg
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hu
  have e : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hd
  have e' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  refine ⟨Matrix.isUnit_nonsing_inv_iff.mpr hu, fun x => ?_⟩
  have h1 := hc (g⁻¹ *ᵥ x)
  rw [mulVec_mulVec, e, one_mulVec] at h1
  calc g⁻¹ * ad L R x = g⁻¹ * (ad L R x * g) * g⁻¹ := by simp only [mul_assoc, e, mul_one]
    _ = g⁻¹ * (g * ad L R (g⁻¹ *ᵥ x)) * g⁻¹ := by rw [h1]
    _ = ad L R (g⁻¹ *ᵥ x) * g⁻¹ := by simp only [← mul_assoc, e', one_mul]

theorem subalgebraSubring_6 (m : ℕ) : ChevalleyGroups.SubringLamCondition m (⊤ : Subring ℂ) :=
  ⟨((m.factorial : ℂ))⁻¹, trivial, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero m)⟩

theorem subalgebraEqMul_4 (hR : ChevalleyGroups.MvPolynomialCardCondition) (hA : ChevalleyGroups.SubfieldCountableCondition) {N l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData N l) (hs : ChevalleyGroups.Std H) :
    ∃ S : Finset (FlipCondition N ℚ), ∀ g : FlipCondition N ℂ, Lie.IsUnitCondition H.L g → ∃ δ ∈ S, ∃ k ∈ ChevalleyGroups.G H ⊤ ⊤, g = k * idealEqFinrank δ := by
  classical
  obtain ⟨c, -, hc⟩ := hR N l H hs
  obtain ⟨c', -, hc'⟩ := hA N l H hs
  obtain ⟨𝒟, -, hMinpolyIdentity_4⟩ := hc' ⊤
  refine ⟨𝒟.image fun δ => ((c'.factorial : ℚ)) • (δ.map (Int.cast : ℤ → ℚ))⁻¹, fun g hg => ?_⟩
  obtain ⟨δ, ⟨hδ, k, hk, e⟩, -⟩ := (hMinpolyIdentity_4 ℂ (subalgebraSubring_6 c') g⁻¹).mp (lieInProof_92 H.L g hg)
  obtain ⟨hKG, hG, -⟩ := hc ⊤ ℂ ⊤ (subalgebraSubring_6 c)
  rw [hKG] at hk
  obtain ⟨-, -, k', hk', hkk'⟩ := hG k hk
  have hMulEqMulEqOneComm : k' * k = 1 := mul_eq_one_comm.mp hkk'
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hg.1
  have e' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  set matrixLog_16 : FlipCondition N ℚ := δ.map (Int.cast : ℤ → ℚ) with hMulEqMulLeMulOfNonnegRight_6
  have hC : matrixLog_16.map (Rat.cast : ℚ → ℂ) = δ.map (Int.cast : ℤ → ℂ) := by
    ext i j; simp [hMulEqMulLeMulOfNonnegRight_6]
  set f : ℂ := (c'.factorial : ℂ) with hf
  have rEqZero : f ≠ 0 := by rw [hf]; exact_mod_cast Nat.factorial_ne_zero c'
  have hB : δ.map (Int.cast : ℤ → ℂ) * (k * g) = f • 1 := by
    rw [← mul_assoc, ← e, smul_mul_assoc, e']
  have hDetIdentity_3 : (δ.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hB
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
    exact pow_ne_zero _ rEqZero this.symm
  have hOnePointNeOneNeZero : IsUnit matrixLog_16.det := by
    refine isUnit_iff_ne_zero.mpr fun h0 => hDetIdentity_3 ?_
    have hm := RingHom.map_det (Rat.castHom ℂ) matrixLog_16
    rw [RingHom.mapMatrix_apply, Rat.coe_castHom, hC] at hm
    rw [← hm, h0, Rat.cast_zero]
  refine ⟨(c'.factorial : ℚ) • matrixLog_16⁻¹, Finset.mem_image.mpr ⟨δ, hδ, rfl⟩, k', hk', ?_⟩
  have hq : idealEqFinrank ((c'.factorial : ℚ) • matrixLog_16⁻¹) = k * g := by
    have hu : IsUnit (δ.map (Int.cast : ℤ → ℂ)).det := isUnit_iff_ne_zero.mpr hDetIdentity_3
    have h2 : δ.map (Int.cast : ℤ → ℂ) * idealEqFinrank ((c'.factorial : ℚ) • matrixLog_16⁻¹) = f • 1 := by
      have : idealEqFinrank ((c'.factorial : ℚ) • matrixLog_16⁻¹) = f • (matrixLog_16⁻¹).map (Rat.cast : ℚ → ℂ) := by
        ext i j; simp [idealEqFinrank, hf]
      have hmul : (matrixLog_16 * matrixLog_16⁻¹).map (Rat.castHom ℂ) = matrixLog_16.map (Rat.castHom ℂ) * (matrixLog_16⁻¹).map (Rat.castHom ℂ) :=
        Matrix.map_mul
      rw [Matrix.mul_nonsing_inv _ hOnePointNeOneNeZero, Matrix.map_one _ (map_zero _) (map_one _)] at hmul
      simp only [Rat.coe_castHom] at hmul
      rw [this, mul_smul_comm, ← hC, ← hmul]
    calc idealEqFinrank ((c'.factorial : ℚ) • matrixLog_16⁻¹) = (δ.map (Int.cast : ℤ → ℂ))⁻¹ * (δ.map (Int.cast : ℤ → ℂ) * idealEqFinrank ((c'.factorial : ℚ) • matrixLog_16⁻¹)) := by
          rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
      _ = (δ.map (Int.cast : ℤ → ℂ))⁻¹ * (δ.map (Int.cast : ℤ → ℂ) * (k * g)) := by rw [h2, hB]
      _ = k * g := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
  rw [hq, ← mul_assoc, hMulEqMulEqOneComm, one_mul]
end

section
variable {N l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData N l) {R : Type} [CommRing R] (μ : Fin l → ℤ)

def SubringCondition_20 (g : FlipCondition N R) : Prop := ∀ i j, g i j ≠ 0 → H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ

variable {H μ}

theorem matrixMulApply_10 {g h : FlipCondition N R} (hg : SubringCondition_20 H μ g) (hh : SubringCondition_20 H μ h) : SubringCondition_20 H μ (g * h) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [hg i k (left_ne_zero_of_mul hk), hh k j (right_ne_zero_of_mul hk)]

theorem subringCondition_32 {g h : FlipCondition N R} (hg : SubringCondition_20 H μ g) (hh : SubringCondition_20 H μ h) : SubringCondition_20 H μ (g + h) := by
  intro i j hij
  by_cases hgij : g i j = 0
  · exact hh i j (by simpa [hgij] using hij)
  · exact hg i j hgij

theorem rightNeZeroOfMul_2 (a : R) {g : FlipCondition N R} (hg : SubringCondition_20 H μ g) : SubringCondition_20 H μ (a • g) := by
  intro i j hij
  exact hg i j (right_ne_zero_of_mul (by simpa using hij))

theorem diagonalInProof_5 (d : Fin N → R) : SubringCondition_20 H μ (diagonal d) := by
  intro i j hij
  by_cases e : i = j
  · rw [e]
  · exact absurd (diagonal_apply_ne d e) hij

theorem diagonalOneDiagonal : SubringCondition_20 H μ (1 : FlipCondition N R) := by
  rw [← diagonal_one]; exact diagonalInProof_5 _

theorem singleCast_3 (L : LieLattice N) (i : Fin N) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  simp [ad, Pi.single_apply, ite_smul, Finset.sum_ite_eq']

theorem singleInProof_30 (i : Fin N) (hi : H.wt i ⬝ᵥ μ = 0) : SubringCondition_20 H μ (ad H.L R (Pi.single i 1)) := by
  intro k j hkj
  rw [singleCast_3, Matrix.map_apply] at hkj
  have hc : H.L.c i k j ≠ 0 := fun h0 => hkj (by rw [h0, Int.cast_zero])
  rw [H.grImpl i j k hc, add_dotProduct, hi, zero_add]

variable (H μ R) in
def submonoidInProof_35 : Submonoid (FlipCondition N R) where
  carrier := {g | SubringCondition_20 H μ g}
  one_mem' := diagonalOneDiagonal
  mul_mem' := matrixMulApply_10

theorem subalgebraLeSubmonoid (Λ : ChevalleyGroups.LtImpl l) (A : Subring R) (hΛ : ∀ v ∈ Λ, v ⬝ᵥ μ = 0) :
    ChevalleyGroups.G H Λ A ≤ submonoidInProof_35 H R μ := by
  unfold ChevalleyGroups.G ChevalleyGroups.T ChevalleyGroups.U
  refine sup_le (Submonoid.closure_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
  · rintro g ⟨ν, u, -, -, rfl⟩
    unfold SubgroupZModCondition.SingleSubmoduleSpanCoprimeData.finrankEqSubmodule
    exact diagonalInProof_5 _
  · rintro g ⟨i, -, hkkInProof, a, -, rfl⟩
    have h0 := singleInProof_30 (R := R) i (hΛ _ hkkInProof)
    unfold ChevalleyGroups.x
    exact subringCondition_32 (subringCondition_32 diagonalOneDiagonal (rightNeZeroOfMul_2 _ h0)) (rightNeZeroOfMul_2 _ (show SubringCondition_20 H μ (ad H.L R (Pi.single i 1) ^ 2) by rw [pow_two]; exact matrixMulApply_10 h0 h0))

theorem subalgebraBound_29 {Λ Λ' : ChevalleyGroups.LtImpl l} (h : Λ ≤ Λ') (A : Subring R) : ChevalleyGroups.G H Λ A ≤ ChevalleyGroups.G H Λ' A := by
  unfold ChevalleyGroups.G ChevalleyGroups.U
  refine sup_le_sup_left (Submonoid.closure_mono ?_) _
  rintro g ⟨i, h1, h2, sumMemSubmodule_2⟩
  exact ⟨i, h1, h h2, sumMemSubmodule_2⟩

theorem subalgebraInProof_99 (A : Subring R) (g : FlipCondition N R) (hg : g ∈ ChevalleyGroups.G H (ChevalleyGroups.evalGt ⊤ μ) A) :
    g ∈ ChevalleyGroups.G H ⊤ A ∧ ∀ i j, g i j ≠ 0 → H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ := by
  refine ⟨subalgebraBound_29 le_top A hg, subalgebraLeSubmonoid (ChevalleyGroups.evalGt ⊤ μ) A ?_ hg⟩
  intro v hvImpl
  have := (AddSubgroup.mem_inf.mp hvImpl).2
  simpa using this
end

section
theorem mvPolynomialIdentity_465 {N : ℕ} {k : Type} [CommRing k] (g : FlipCondition N k) (Q : MvPolynomial (Fin N) ℤ) (y : Fin N → k) :
    MvPolynomial.eval y (constantCoeffEqAdd (Int.castRingHom k) g Q) = MvPolynomial.aeval (g *ᵥ y) Q := by
  unfold constantCoeffEqAdd
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  congr 1
  · exact Subsingleton.elim _ _
  · funext i
    simp [mulVec, dotProduct, Matrix.map_apply, map_sum]

theorem castRingHomIffMvPolynomial {N : ℕ} {k : Type} [Field k] [Infinite k] (g : FlipCondition N k) (Q : MvPolynomial (Fin N) ℤ) :
    constantCoeffEqAdd (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q ↔
      ∀ y, MvPolynomial.aeval (g *ᵥ y) Q = MvPolynomial.aeval y Q := by
  have hm : ∀ y, MvPolynomial.eval y (MvPolynomial.map (Int.castRingHom k) Q) = MvPolynomial.aeval y Q := by
    intro y; rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]; congr 1
  constructor
  · intro h y
    rw [← mvPolynomialIdentity_465, h, hm]
  · intro h
    apply MvPolynomial.funext
    intro y
    rw [mvPolynomialIdentity_465, hm, h]

theorem subalgebraInProof_100 {c c' : ℕ} (h : c ≤ c') {R : Type} [CommRing R] {A : Subring R} (hc : ChevalleyGroups.SubringLamCondition c' A) : ChevalleyGroups.SubringLamCondition c A := by
  obtain ⟨b, hb, e⟩ := hc
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  refine ⟨b * m, A.mul_mem hb (natCast_mem A m), ?_⟩
  rw [hm, Nat.cast_mul] at e
  rw [← e]; ring

theorem infiniteEqMvPolynomial (hR : ChevalleyGroups.MvPolynomialCardCondition) (hI : ChevalleyGroups.IdealValuationSubringCondition) {N l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData N l) (hs : ChevalleyGroups.Std H) :
    ∃ (c : ℕ) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)), ∀ (k : Type) [Field k] [Infinite k], ChevalleyGroups.SubringLamCondition c (⊤ : Subring k) →
      ∀ g ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring k), Lie.IsUnitCondition H.L g ∧
        ∀ Q ∈ 𝒬, constantCoeffEqAdd (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q := by
  obtain ⟨c1, -, hc1⟩ := hR N l H hs
  obtain ⟨c2, -, hc2Impl⟩ := hI N l H hs
  obtain ⟨𝒬, offInProof⟩ := hc2Impl ⊤
  refine ⟨max c1 c2, 𝒬, fun k _ _ hok g hg => ?_⟩
  obtain ⟨hKG, hG, -⟩ := hc1 ⊤ k ⊤ (subalgebraInProof_100 (le_max_left _ _) hok)
  refine ⟨(hG g hg).1, fun Q hQ => (castRingHomIffMvPolynomial g Q).mpr fun y => ?_⟩
  exact (offInProof k (subalgebraInProof_100 (le_max_right _ _) hok)).1 Q hQ g (hKG ▸ hg) y
end

section
variable {N l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData N l} {R : Type} [CommRing R] {μ : Fin l → ℤ}

variable (H μ) in
def SubringCondition_25 (X : FlipCondition N R) : Prop := ∀ i j, X i j ≠ 0 → H.wt j ⬝ᵥ μ < H.wt i ⬝ᵥ μ

theorem absurdInProof_4 : SubringCondition_25 H μ (0 : FlipCondition N R) := fun _ _ h => absurd rfl h

theorem subringCondition_31 {X Y : FlipCondition N R} (hX : SubringCondition_25 H μ X) (hY : SubringCondition_25 H μ Y) : SubringCondition_25 H μ (X + Y) := by
  intro i j hij
  by_cases h : X i j = 0
  · exact hY i j (by simpa [h] using hij)
  · exact hX i j h

theorem rightNeZeroOfMul (a : R) {X : FlipCondition N R} (hX : SubringCondition_25 H μ X) : SubringCondition_25 H μ (a • X) :=
  fun i j hij => hX i j (right_ne_zero_of_mul (by simpa using hij))

theorem matrixMulApply_13 {X Y : FlipCondition N R} (hX : SubringCondition_25 H μ X) (hY : SubringCondition_25 H μ Y) : SubringCondition_25 H μ (X * Y) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  exact (hY k j (right_ne_zero_of_mul hk)).trans (hX i k (left_ne_zero_of_mul hk))

theorem matrixMulApply_8 {g X : FlipCondition N R} (hg : SubringCondition_20 H μ g) (hX : SubringCondition_25 H μ X) : SubringCondition_25 H μ (g * X) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [hg i k (left_ne_zero_of_mul hk)]; exact hX k j (right_ne_zero_of_mul hk)

theorem matrixMulApply_11 {g X : FlipCondition N R} (hX : SubringCondition_25 H μ X) (hg : SubringCondition_20 H μ g) : SubringCondition_25 H μ (X * g) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [← hg k j (right_ne_zero_of_mul hk)]; exact hX i k (left_ne_zero_of_mul hk)

theorem singleInProof_42 (i : Fin N) (hi : 0 < H.wt i ⬝ᵥ μ) : SubringCondition_25 H μ (ad H.L R (Pi.single i 1)) := by
  intro k j hkj
  rw [singleCast_3, Matrix.map_apply] at hkj
  have hc : H.L.c i k j ≠ 0 := fun h0 => hkj (by rw [h0, Int.cast_zero])
  rw [H.grImpl i j k hc, add_dotProduct]; linarith

theorem unfoldSubalgebra (A : Subring R) (Λ : ChevalleyGroups.LtImpl l) (ν : Fin l → ℤ) (u : FlipCondition N R) (hu : u ∈ ChevalleyGroups.mvPolynomialInProof_6 H Λ A ν) :
    SubringCondition_25 H ν (u - 1) := by
  unfold ChevalleyGroups.mvPolynomialInProof_6 ChevalleyGroups.U at hu
  induction hu using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, -, ⟨-, hpos⟩, a, -, rfl⟩ := hx
    have h0 := singleInProof_42 (R := R) (μ := ν) (H := H) i hpos
    unfold ChevalleyGroups.x
    rw [show ∀ (X : FlipCondition N R) (b : R), 1 + a • X + b • X ^ 2 - 1 = a • X + b • (X * X) from
      fun X b => by rw [pow_two]; abel]
    exact subringCondition_31 (rightNeZeroOfMul _ h0) (rightNeZeroOfMul _ (matrixMulApply_13 h0 h0))
  | one => simpa using (absurdInProof_4 : SubringCondition_25 H ν (0 : FlipCondition N R))
  | mul x y _ _ hx hy =>
    rw [show x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) by noncomm_ring]
    exact subringCondition_31 (subringCondition_31 hx hy) (matrixMulApply_13 hx hy)

theorem mulEqOne_91 (hx : ∀ i, H.wt i ≠ 0 → ∀ a b : R, ChevalleyGroups.x H i a * ChevalleyGroups.x H i b = ChevalleyGroups.x H i (a + b))
    (A : Subring R) (Λ : ChevalleyGroups.LtImpl l) (ν : Fin l → ℤ) (u : FlipCondition N R) (hu : u ∈ ChevalleyGroups.mvPolynomialInProof_6 H Λ A ν) :
    ∃ v ∈ ChevalleyGroups.mvPolynomialInProof_6 H Λ A ν, v * u = 1 := by
  unfold ChevalleyGroups.mvPolynomialInProof_6 ChevalleyGroups.U at hu ⊢
  induction hu using Submonoid.closure_induction with
  | mem x hx' =>
    obtain ⟨i, hi, hΨ, a, ha, rfl⟩ := hx'
    refine ⟨ChevalleyGroups.x H i (-a), Submonoid.subset_closure ⟨i, hi, hΨ, -a, A.neg_mem ha, rfl⟩, ?_⟩
    rw [hx i hi, neg_add_cancel]
    simp [ChevalleyGroups.x]
  | one => exact ⟨1, one_mem _, one_mul 1⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v1, hv1, e1⟩ := hx
    obtain ⟨v2, hv2Impl, e2⟩ := hy
    exact ⟨v2 * v1, mul_mem hv2Impl hv1, by rw [mul_assoc, ← mul_assoc v1, e1, one_mul, e2]⟩

theorem isUnitSubalgebra (ν : Fin l → ℤ) (g : FlipCondition N R) (hg : SubringCondition_20 H ν g) (hu : IsUnit g.det) :
    IsUnit (ChevalleyGroups.lead H ν g) := by
  classical
  have e := Matrix.twoBlockTriangular_det g (fun i => 0 ≤ H.wt i ⬝ᵥ ν) (fun i hi j hj => by
    by_contra h
    exact hi (hg i j h ▸ hj))
  rw [e] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem gMemSubalgebra_2 (hR : ChevalleyGroups.MvPolynomialCardCondition) (hB : ChevalleyGroups.NumberFieldFinrankCondition_2) (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData N l) (hs : ChevalleyGroups.Std H) :
    ∃ c : ℕ, ∀ (k : Type) [Field k], ChevalleyGroups.SubringLamCondition c (⊤ : Subring k) → ∀ (μ : Fin l → ℤ) (g : FlipCondition N k),
      g ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring k) → SubringCondition_20 H μ g → g ∈ ChevalleyGroups.G H (ChevalleyGroups.evalGt ⊤ μ) (⊤ : Subring k) := by
  obtain ⟨c1, -, hc1⟩ := hR N l H hs
  obtain ⟨c2, -, hc2Impl⟩ := hB N l H hs
  refine ⟨max c1 c2, fun k _ hok μ g hg hgr => ?_⟩
  have submoduleInProof_165 := subalgebraInProof_100 (le_max_left _ _) hok
  have hLeMaxRightIdentity_17 := subalgebraInProof_100 (le_max_right _ _) hok
  obtain ⟨-, hG1Impl, hx1⟩ := hc1 ⊤ k ⊤ submoduleInProof_165
  obtain ⟨-, mvPolynomialEval_42, -⟩ := hc1 (ChevalleyGroups.evalGt ⊤ μ) k ⊤ submoduleInProof_165
  obtain ⟨hLieIdentity, -, g', -, hgg'⟩ := hG1Impl g hg
  have hdetImpl : IsUnit g.det := by
    have := congrArg Matrix.det hgg'
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  obtain ⟨u, hu, u', hu', m, hm, hgeqImpl⟩ := (hc2Impl ⊤ k hLeMaxRightIdentity_17 μ g hLieIdentity).2 inferInstance hg (isUnitSubalgebra μ g hgr hdetImpl)
  have hx : ∀ i, H.wt i ≠ 0 → ∀ a b : k, ChevalleyGroups.x H i a * ChevalleyGroups.x H i b = ChevalleyGroups.x H i (a + b) := fun i hi => (hx1 i hi).1
  obtain ⟨v, hvImpl, hValuationIdentity_18⟩ := mulEqOne_91 hx ⊤ ⊤ μ u' hu'
  have hu'v : u' * v = 1 := mul_eq_one_comm.mp hValuationIdentity_18
  obtain ⟨-, -, m', hm', hmm'⟩ := mvPolynomialEval_42 m hm
  have hMulEqMulEqOneComm_3 : m' * m = 1 := mul_eq_one_comm.mp hmm'
  have hHmIdentity_3 : SubringCondition_20 H μ m' := (subalgebraInProof_99 ⊤ m' hm').2
  have hAsIdealIff : SubringCondition_25 H (-μ) (u - 1) := unfoldSubalgebra ⊤ ⊤ (-μ) u hu
  have hPv : SubringCondition_25 H μ (v - 1) := unfoldSubalgebra ⊤ ⊤ μ v hvImpl
  have hUEqTwo : u = g * v * m' := by
    calc u = u * m * (u' * v) * m' := by rw [hu'v, mul_one, mul_assoc, hmm', mul_one]
      _ = g * v * m' := by rw [hgeqImpl]; simp only [mul_assoc]
  have hMulIdentity_36 : SubringCondition_25 H μ (g * (v - 1) * m') := matrixMulApply_11 (matrixMulApply_8 hgr hPv) hHmIdentity_3
  have e : u = g * m' + g * (v - 1) * m' := by rw [hUEqTwo]; noncomm_ring
  have hg' : SubringCondition_20 H μ (g * m') := matrixMulApply_10 hgr hHmIdentity_3
  have key : g * m' = 1 := by
    ext i j
    by_cases hd : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ
    · have h1 : (u - 1) i j = 0 := by
        by_contra h
        have := hAsIdealIff i j h
        simp only [dotProduct_neg] at this
        linarith
      have h2 : (g * (v - 1) * m') i j = 0 := by
        by_contra h
        have := hMulIdentity_36 i j h
        linarith
      have h3 := congrFun (congrFun e i) j
      rw [Matrix.add_apply] at h3
      rw [Matrix.sub_apply, sub_eq_zero] at h1
      rw [h1, h2, add_zero] at h3
      exact h3.symm
    · have h3 : (g * m') i j = 0 := by
        by_contra h
        exact hd (hg' i j h)
      rw [h3, Matrix.one_apply_ne (fun e => hd (by rw [e]))]
  have : g = m := by rw [← one_mul m, ← key, mul_assoc, hMulEqMulEqOneComm_3, mul_one]
  rw [this]; exact hm
end

def SubalgebraStdCondition_5 : Prop := ∀ N l (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData N l), ChevalleyGroups.Std H → ∃ c : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k],
  ChevalleyGroups.SubringLamCondition c (⊤ : Subring k) → ∀ ψ : FlipCondition N k, Lie.IsUnitCondition H.L ψ → (∀ y, ChevalleyGroups.AddSubgroupIsOpenDifferentiableOn H y → ψ *ᵥ y = y) → ψ ∈ ChevalleyGroups.G H ⊤ ⊤

section
variable {N l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData N l}

theorem lieInProof_34 {R : Type} [CommRing R] {g h : FlipCondition N R} (hg : Lie.IsUnitCondition H.L g) (hh : Lie.IsUnitCondition H.L h) :
    Lie.IsUnitCondition H.L (g * h) := by
  refine ⟨hg.1.mul hh.1, fun x => ?_⟩
  rw [mul_assoc, hh.2 x, ← mul_assoc, hg.2 (h *ᵥ x), mulVec_mulVec, mul_assoc]

theorem valueEqZero_1435 (hs : ChevalleyGroups.Std H) (i : Fin N) (h : H.wt i ⬝ᵥ 1 = 0) : H.wt i = 0 := by
  have hsum : ∑ k, H.wt i k = 0 := by simpa [dotProduct] using h
  rcases hs.base.2 i with hp | hn
  · funext k
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hp k)).mp hsum k (Finset.mem_univ k)
  · funext k
    have := (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => hn k)).mp hsum k (Finset.mem_univ k)
    simpa using this

theorem subalgebraInProof_133 (hs : ChevalleyGroups.Std H) {R : Type} [CommRing R] (φ : FlipCondition N R)
    (hφ : ∀ i j, φ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1) (y : MatrixMvPolynomialCondition N R) (hy : ChevalleyGroups.AddSubgroupIsOpenDifferentiableOn H y) : ChevalleyGroups.AddSubgroupIsOpenDifferentiableOn H (φ *ᵥ y) := by
  intro i hi
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hyjImpl : y j = 0
  · rw [hyjImpl, mul_zero]
  · have hwjImpl : H.wt j = 0 := by by_contra h; exact hyjImpl (hy j h)
    by_cases hValueEqZero_67 : φ i j = 0
    · rw [hValueEqZero_67, zero_mul]
    · exact absurd (valueEqZero_1435 hs i     (by rw [hφ i j hValueEqZero_67, hwjImpl, zero_dotProduct])) hi

theorem yIdentity_37 {R : Type} [CommRing R] (A : Subring R) (t : FlipCondition N R) (ht : t ∈ ChevalleyGroups.T H A) (y : MatrixMvPolynomialCondition N R)
    (hy : ChevalleyGroups.AddSubgroupIsOpenDifferentiableOn H y) : t *ᵥ y = y := by
  unfold ChevalleyGroups.T at ht
  induction ht using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨ν, u, -, -, rfl⟩ := hx
    funext i
    unfold SubgroupZModCondition.SingleSubmoduleSpanCoprimeData.finrankEqSubmodule
    rw [mulVec_diagonal]
    by_cases hi : H.wt i = 0
    · rw [hi, zero_dotProduct, zpow_zero, Units.val_one, one_mul]
    · rw [hy i hi, mul_zero]
  | one => exact one_mulVec y
  | mul x x' _ _ hx hx' => rw [← mulVec_mulVec, hx', hx]

theorem subalgebraIffLie_2 (hR : ChevalleyGroups.MvPolynomialCardCondition) (hA : ChevalleyGroups.SubfieldCountableCondition) (hI : ChevalleyGroups.IdealValuationSubringCondition) (hbasisInr : ChevalleyGroups.ForAllDataSubringCondition) (hF : SubalgebraStdCondition_5)
    (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData N l) (hs : ChevalleyGroups.Std H) : ∃ (c : ℕ) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)),
      ∀ (k : Type) [Field k] [IsAlgClosed k], ChevalleyGroups.SubringLamCondition c (⊤ : Subring k) → ∀ g : FlipCondition N k,
        (g ∈ ChevalleyGroups.G H ⊤ ⊤ ↔ Lie.IsUnitCondition H.L g ∧ ∀ Q ∈ 𝒬, constantCoeffEqAdd (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q) := by
  classical
  obtain ⟨c1, -, hc1⟩ := hR N l H hs
  obtain ⟨c2, -, hc2Impl⟩ := hA N l H hs
  obtain ⟨c3Impl, -, hc3⟩ := hI N l H hs
  obtain ⟨ofNatCond, -, hc4Impl⟩ := hbasisInr N l H hs
  obtain ⟨ofNatCond_2, complexInProof_9⟩ := hF N l H hs
  obtain ⟨𝒟, hUnit_5, hMinpolyIdentity_4⟩ := hc2Impl ⊤
  obtain ⟨𝒬, offInProof⟩ := hc3 ⊤
  refine ⟨max (max (max c1 c2) (max c3Impl ofNatCond)) ofNatCond_2, 𝒬, fun k _ _ hok g => ?_⟩
  have submoduleInProof_165 : ChevalleyGroups.SubringLamCondition c1 (⊤ : Subring k) := subalgebraInProof_100 (by omega) hok
  have hLeMaxRightIdentity_17 : ChevalleyGroups.SubringLamCondition c2 (⊤ : Subring k) := subalgebraInProof_100 (by omega) hok
  have hSubalgebraIdentity_26 : ChevalleyGroups.SubringLamCondition c3Impl (⊤ : Subring k) := subalgebraInProof_100 (by omega) hok
  have hSubalgebraIdentity_24 : ChevalleyGroups.SubringLamCondition ofNatCond (⊤ : Subring k) := subalgebraInProof_100 (by omega) hok
  have addEqZero_9 : ChevalleyGroups.SubringLamCondition ofNatCond_2 (⊤ : Subring k) := subalgebraInProof_100 (by omega) hok
  obtain ⟨hKG, hG, -⟩ := hc1 ⊤ k ⊤ submoduleInProof_165
  obtain ⟨hCoeffMembership, polynomialCondition_12⟩ := offInProof k hSubalgebraIdentity_26
  have hMvPolynomialIdentity_14 : ∀ h ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring k), ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (h *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun h hh Q hQ y => hCoeffMembership Q hQ h (hKG ▸ hh) y
  constructor
  · intro hg
    exact ⟨(hG g hg).1, fun Q hQ => (castRingHomIffMvPolynomial g Q).mpr (hMvPolynomialIdentity_14 g hg Q hQ)⟩
  rintro ⟨hLieIdentity, hQ⟩
  have hQ' : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (g *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun Q h => (castRingHomIffMvPolynomial g Q).mp (hQ Q h)
  obtain ⟨δ, ⟨hδ, kkImpl, hkkImpl, e⟩, -⟩ := (hMinpolyIdentity_4 k hLeMaxRightIdentity_17 g).mp hLieIdentity
  rw [hKG] at hkkImpl
  obtain ⟨-, -, hHkIdentity_2, hkk', hHkk⟩ := hG kkImpl hkkImpl
  have hMulEqMulEqOneComm : hHkIdentity_2 * kkImpl = 1 := mul_eq_one_comm.mp hHkk
  set φ := g * hHkIdentity_2 with hφ
  have hφg : φ * kkImpl = g := by rw [hφ, mul_assoc, hMulEqMulEqOneComm, mul_one]
  have hLieEqHkk : Lie.IsUnitCondition H.L φ := lieInProof_34 hLieIdentity (hG hHkIdentity_2 hkk').1
  have hMvPolynomialIdentity_23 : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (φ *ᵥ y) Q = MvPolynomial.aeval y Q := by
    intro Q isMaximalInProof_12 y
    rw [hφ, ← mulVec_mulVec, hQ' Q isMaximalInProof_12, hMvPolynomialIdentity_14 hHkIdentity_2 hkk' Q isMaximalInProof_12]
  obtain ⟨b, -, hb⟩ := hLeMaxRightIdentity_17
  have hMvPolynomialNeRightNeZeroOfMul : φ = b • δ.map (Int.cast : ℤ → k) := by
    have : (c2.factorial : k) • φ = δ.map (Int.cast : ℤ → k) := by
      rw [hφ, ← smul_mul_assoc, e, mul_assoc, hHkk, mul_one]
    rw [← this, smul_smul, hb, one_smul]
  have hUnit : ∀ i j, φ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1 := by
    intro i j hij
    rw [hMvPolynomialNeRightNeZeroOfMul] at hij
    refine hUnit_5 δ hδ i j fun h0 => hij ?_
    simp [h0]
  obtain ⟨𝒩, -, hUnit_2, subringInProof_503⟩ := (hc4Impl ⊤ k hSubalgebraIdentity_24).2.2
  have hptImpl : ∀ y, ChevalleyGroups.AddSubgroupIsOpenDifferentiableOn H y → ∃ w ∈ 𝒩, φ *ᵥ y = w *ᵥ y := by
    intro y hy
    obtain ⟨w, hNBound_6, hw⟩ := polynomialCondition_12 y (φ *ᵥ y) hy (subalgebraInProof_133 hs φ hUnit y hy) fun P hP => (hMvPolynomialIdentity_23 P hP y).symm
    obtain ⟨w₀, hw₀, t, ht, rfl⟩ := subringInProof_503 w hNBound_6
    exact ⟨w₀, hw₀, by rw [hw, ← mulVec_mulVec, yIdentity_37 ⊤ t ht y hy]⟩
  set P : FlipCondition N k := diagonal fun i => if H.wt i = 0 then 1 else 0 with hP
  have hPc : ∀ x, ChevalleyGroups.AddSubgroupIsOpenDifferentiableOn H (P *ᵥ x) := by
    intro x i hi; rw [hP, mulVec_diagonal, if_neg hi, zero_mul]
  have hAlgebraicNumbersDivisibility : ∀ y, ChevalleyGroups.AddSubgroupIsOpenDifferentiableOn H y → P *ᵥ y = y := by
    intro y hy; funext i; rw [hP, mulVec_diagonal]
    by_cases hi : H.wt i = 0
    · rw [if_pos hi, one_mul]
    · rw [if_neg hi, zero_mul, hy i hi]
  obtain ⟨w₀, hw₀, hSubalgebra_6⟩ : ∃ w ∈ 𝒩, ∀ y, ChevalleyGroups.AddSubgroupIsOpenDifferentiableOn H y → φ *ᵥ y = w *ᵥ y := by
    by_contra hNeInProof
    push_neg at hNeInProof
    have hne' : ∀ w : 𝒩, LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)) ≠ ⊤ := by
      intro w htop
      obtain ⟨y, hy, hyneImpl⟩ := hNeInProof w.1 w.2
      apply hyneImpl
      have : ((φ - w.1) * P) *ᵥ y = 0 := by
        have := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : y ∈ LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)))
        simpa [sub_mul, sub_mulVec] using this
      rw [← mulVec_mulVec, hAlgebraicNumbersDivisibility y hy, sub_mulVec, sub_eq_zero] at this
      exact this
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hne'
    obtain ⟨w, hw, hwe⟩ := hptImpl (P *ᵥ x) (hPc x)
    apply hx ⟨w, hw⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, ← mulVec_mulVec, sub_mulVec, hwe, sub_self]
  have hSubalgebraIdentity_25 : w₀ ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring k) := (hUnit_2 hw₀).1
  obtain ⟨hUnit_3, -, w₀', hUnit_6, hUnit_4⟩ := hG w₀ hSubalgebraIdentity_25
  have hMulEqMulEqOneComm_2 : w₀' * w₀ = 1 := mul_eq_one_comm.mp hUnit_4
  have hψ : w₀' * φ ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring k) := by
    refine complexInProof_9 k addEqZero_9 (w₀' * φ) (lieInProof_34 (hG w₀' hUnit_6).1 hLieEqHkk) fun y hy => ?_
    rw [← mulVec_mulVec, hSubalgebra_6 y hy, mulVec_mulVec, hMulEqMulEqOneComm_2, one_mulVec]
  have : g = w₀ * (w₀' * φ) * kkImpl := by rw [← mul_assoc, hUnit_4, one_mul, hφg]
  rw [this]
  exact mul_mem (mul_mem hSubalgebraIdentity_25 hψ) hkkImpl
end

section
variable {N l : ℕ}

theorem mvPolynomialIdentity_461 (Q : MvPolynomial (Fin N) ℤ) (v : Fin N → Polynomial ℂ) (t : ℂ) :
    (MvPolynomial.aeval v Q).eval t = MvPolynomial.aeval (fun i => (v i).eval t) Q := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, ← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left]
  congr 1
  exact Subsingleton.elim _ _

theorem lieMemSubalgebra (hR : ChevalleyGroups.MvPolynomialCardCondition) (hA : ChevalleyGroups.SubfieldCountableCondition) (hI : ChevalleyGroups.IdealValuationSubringCondition) (hbasisInr : ChevalleyGroups.ForAllDataSubringCondition) (hF : SubalgebraStdCondition_5)
    (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData N l) (hs : ChevalleyGroups.Std H) : ∀ Z : MatrixMvPolynomialCondition N ℂ, ad H.L ℂ Z ^ 3 = 0 → Lie.expBound_7 H.L Z ∈ ChevalleyGroups.G H ⊤ ⊤ := by
  classical
  obtain ⟨c, 𝒬, hsep⟩ := subalgebraIffLie_2 hR hA hI hbasisInr hF H hs
  obtain ⟨S, hS⟩ := subalgebraEqMul_4 hR hA H hs
  intro Z hZImpl
  have hiff := hsep ℂ (subalgebraSubring_6 c)
  refine (hiff _).mpr ⟨lieExpBound H.L Z hZImpl, fun Q hQ => (castRingHomIffMvPolynomial _ Q).mpr fun y => ?_⟩
  have hMvPolynomialIdentity_14 : ∀ h ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring ℂ), ∀ y, MvPolynomial.aeval (h *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun h hh y => (castRingHomIffMvPolynomial h Q).mp (((hiff h).mp hh).2 Q hQ) y
  set D := ad H.L ℂ Z with hD
  set v : Fin N → Polynomial ℂ := fun i => Polynomial.C (y i) + Polynomial.X * Polynomial.C ((D *ᵥ y) i) +
    Polynomial.X ^ 2 * Polynomial.C ((2:ℂ)⁻¹ * ((D * D) *ᵥ y) i) with hvImpl
  set F := MvPolynomial.aeval v Q with hArgIdentity
  have logHeightLeFinrank : ∀ t : ℂ, F.eval t = MvPolynomial.aeval (Lie.expBound_7 H.L (t • Z) *ᵥ y) Q := by
    intro t
    rw [hArgIdentity, mvPolynomialIdentity_461]
    refine congrArg (fun w => MvPolynomial.aeval w Q) (funext fun i => ?_)
    simp only [hvImpl, Lie.expBound_7, smulSumSmulSmulEq_5, smul_pow, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, pow_two, smul_smul, smul_mul_assoc, mul_smul_comm, ← hD]
    ring
  have hvalImpl : ∀ t : ℂ, F.eval t ∈ S.image fun δ => MvPolynomial.aeval (idealEqFinrank δ *ᵥ y) Q := by
    intro t
    have hLieIdentity : Lie.IsUnitCondition H.L (Lie.expBound_7 H.L (t • Z)) :=
      lieExpBound H.L (t • Z) (by rw [smulSumSmulSmulEq_5, smul_pow, hZImpl, smul_zero])
    obtain ⟨δ, hδ, kkImpl, hkkImpl, e⟩ := hS _ hLieIdentity
    rw [logHeightLeFinrank, e, ← mulVec_mulVec, hMvPolynomialIdentity_14 kkImpl hkkImpl]
    exact Finset.mem_image_of_mem _ hδ
  have hprodImpl : ∏ s ∈ S.image (fun δ => MvPolynomial.aeval (idealEqFinrank δ *ᵥ y) Q), (F - Polynomial.C s) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    convert Set.infinite_univ (α := ℂ)
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, Polynomial.IsRoot, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_C]
    exact Finset.prod_eq_zero (hvalImpl t) (sub_self _)
  obtain ⟨s, -, hs0⟩ := Finset.prod_eq_zero_iff.mp hprodImpl
  have hFc : F = Polynomial.C s := sub_eq_zero.mp hs0
  have h1 := logHeightLeFinrank 1
  have h0 := logHeightLeFinrank 0
  rw [one_smul] at h1
  have e0 : Lie.expBound_7 H.L ((0 : ℂ) • Z) = 1 := by
    simp [Lie.expBound_7, valueEqZero_1470]
  rw [e0, one_mulVec] at h0
  rw [← h1, ← h0, hFc, Polynomial.eval_C, Polynomial.eval_C]

theorem hbasisInrMax (hR : ChevalleyGroups.MvPolynomialCardCondition) (hB : ChevalleyGroups.NumberFieldFinrankCondition_2) (hbasisInr : ChevalleyGroups.ForAllDataSubringCondition) (hA : ChevalleyGroups.SubfieldCountableCondition) (hI : ChevalleyGroups.IdealValuationSubringCondition) (hF : SubalgebraStdCondition_5) :
    SubalgebraStdCondition_3 := by
  intro N l H hs
  obtain ⟨c, 𝒬, hsep⟩ := subalgebraIffLie_2 hR hA hI hbasisInr hF H hs
  obtain ⟨c', hBallMembership_4⟩ := gMemSubalgebra_2 hR hB H hs
  obtain ⟨S, hS⟩ := subalgebraEqMul_4 hR hA H hs
  refine ⟨𝒬, ⟨max c c', fun k _ _ hok g => ⟨hsep k (subalgebraInProof_100 (le_max_left _ _) hok) g, fun μ =>
    ⟨fun h => subalgebraInProof_99 ⊤ g h, fun h => hBallMembership_4 k (subalgebraInProof_100 (le_max_right _ _) hok) μ g h.1 h.2⟩⟩⟩,
    ⟨S, hS⟩, lieMemSubalgebra hR hA hI hbasisInr hF H hs⟩
end

end PureShimura.IntegralLieConnections
