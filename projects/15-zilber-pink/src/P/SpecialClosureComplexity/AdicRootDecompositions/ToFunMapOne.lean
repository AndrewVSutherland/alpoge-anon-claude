import Mathlib
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.Val

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix
section isNilpotentInProof_25
variable {K : Type} [Field K] (v : Val K)

theorem oneBound_73 (m : ℕ) : v.ν (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ k ih => push_cast; exact (v.sumLeMul _ _).trans (max_le ih (by simp))

theorem oneBound_260 (m : ℤ) : v.ν (m : K) ≤ 1 := by
  cases m with
  | ofNat k => simpa using oneBound_73 v k
  | negSucc k => simp only [Int.cast_negSucc, AbsoluteValue.map_neg]; exact_mod_cast oneBound_73 v (k + 1)

variable {n : ℕ} (L : LieLattice n)

theorem detLeOne_7 : v.ν (isKillingDistinct L K).det ≤ 1 := by
  have e : (isKillingDistinct L K).det = (((isKillingDistinct L ℤ).det : ℤ) : K) := (Int.cast_det (isKillingDistinct L ℤ)).symm
  rw [e]; exact oneBound_260 v _

theorem oneLeFactorial_3 {c : ℕ} {b : ℝ} (ok : SubringLamCondition L v c b) : 1 ≤ b ∧ ∀ k : ℕ, k ≤ 2 * c → 1 ≤ b * v.ν (k.factorial : K) := by
  have h1 := ok.2
  rw [map_mul] at h1
  have a := detLeOne_7 v L
  have f := oneBound_73 v (2 * c).factorial
  have a0 := v.ν.nonneg (isKillingDistinct L K).det
  have pairIdentity := v.ν.nonneg ((2 * c).factorial : K)
  have bp : 0 < b := by
    by_contra hb; push_neg at hb
    nlinarith [mul_nonneg pairIdentity a0]
  refine ⟨?_, fun k hk => ?_⟩
  · nlinarith [mul_le_mul f a a0 zero_le_one]
  · obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hk
    have e : ((2 * c).factorial : K) = (k.factorial : K) * (q : K) := by exact_mod_cast congrArg (Nat.cast : ℕ → K) hq
    have hle : v.ν ((2 * c).factorial : K) ≤ v.ν (k.factorial : K) := by
      rw [e, map_mul]
      exact (mul_le_mul_of_nonneg_left (oneBound_73 v q) (v.ν.nonneg _)).trans (mul_one _).le
    nlinarith [mul_le_mul_of_nonneg_right hle a0, mul_le_mul_of_nonneg_left a (v.ν.nonneg (k.factorial : K))]

theorem matrixInProof_368 {r : ℝ} {x : MatrixMvPolynomialCondition n K} (tendstoGtAtTop : 0 ≤ r) (hx : subringInProof v r x) : matrixInProof_25 v r (ad L K x) := fun p q => by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact logBound_12 _ tendstoGtAtTop fun i _ => by
    rw [map_mul]; exact (mul_le_mul (hx i) (oneBound_260 v _) (v.ν.nonneg _) tendstoGtAtTop).trans (mul_one r).le

variable {v} in
theorem matrixInProof_549 {r s : ℝ} {A : FlipCondition n K} (a : matrixInProof_25 v r A) (h : r ≤ s) : matrixInProof_25 v s A := fun p q => (a p q).trans h

variable {v} in
theorem matrixInProof_599 {r : ℝ} (tendstoGtAtTop : 0 ≤ r) {A : FlipCondition n K} (a : matrixInProof_25 v r A) (k : ℕ) : matrixInProof_25 v (r ^ k) (A ^ k) := by
  induction k with
  | zero => simpa using (matrixMatrix_2 : matrixInProof_25 v 1 (1 : FlipCondition n K))
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul a (pow_nonneg tendstoGtAtTop _) tendstoGtAtTop

variable [CharZero K]

variable {v} in
theorem matrixInProof_573 {s t : ℝ} {q : ℚ} (hq : v.ν (q : K) ≤ s) (s0 : 0 ≤ s) {A : FlipCondition n K} (a : matrixInProof_25 v t A) :
    matrixInProof_25 v (s * t) (q • A) := fun p p' => by
  rw [Matrix.smul_apply, Rat.smul_def, map_mul]
  exact mul_le_mul hq (a p p') (v.ν.nonneg _) s0

theorem powEqZero_18 {A : FlipCondition n K} (hA : IsNilpotent A) : A ^ n = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA
  have h2 : A.charpoly = Polynomial.X ^ Fintype.card (Fin n) := sub_eq_zero.1 h1.eq_zero
  have := Matrix.aeval_self_charpoly A
  rwa [h2, map_pow, Polynomial.aeval_X, Fintype.card_fin] at this

theorem commuteIsNilpotent {A w : FlipCondition n K} (hA : IsNilpotent A) (hc : Commute w A) : Commute w (IsNilpotent.exp A) := by
  rw [IsNilpotent.exp_eq_sum (powEqZero_18 hA)]
  exact Commute.sum_right _ _ _ fun i _ => (hc.pow_right i).smul_right _

end isNilpotentInProof_25

section isNilpotentInProof_23
variable {n : ℕ} (L : LieLattice n) (K : Type) [Field K] [CharZero K]

def LieDerivationCarrier {n : ℕ} (_ : LieLattice n) (K : Type) : Type := MatrixMvPolynomialCondition n K

instance instAddCommGroupInProof_5 : AddCommGroup (LieDerivationCarrier L K) := inferInstanceAs (AddCommGroup (MatrixMvPolynomialCondition n K))

instance instLieRingInProof_3 : LieRing (LieDerivationCarrier L K) :=
  { (inferInstance : AddCommGroup (LieDerivationCarrier L K)) with
    bracket := fun x y => (ad L K x *ᵥ y : MatrixMvPolynomialCondition n K)
    add_lie := fun x y z => (congrArg (· *ᵥ (id z : MatrixMvPolynomialCondition n K)) (PureShimura.L.addIdentity_2 (L := L) (id x : MatrixMvPolynomialCondition n K) (id y))).trans
      (add_mulVec _ _ _)
    lie_add := fun x y z => mulVec_add (ad L K x) (id y : MatrixMvPolynomialCondition n K) (id z)
    lie_self := fun x => PureShimura.L.valueEqZero_5 (L := L) x
    leibniz_lie := fun x y z => PureShimura.L.arithmeticEqMvPolynomial (L := L) x y z }

instance instModuleInProof_2 : Module K (LieDerivationCarrier L K) := inferInstanceAs (Module K (MatrixMvPolynomialCondition n K))
instance instLieAlgebraInProof_3 : LieAlgebra K (LieDerivationCarrier L K) where
  lie_smul := fun t x y => Matrix.mulVec_smul (ad L K x) t (id y : MatrixMvPolynomialCondition n K)
instance instModuleInProof_4 : Module ℚ (LieDerivationCarrier L K) := inferInstanceAs (Module ℚ (MatrixMvPolynomialCondition n K))

variable {L K}

theorem isNilpotentExp_3 {y : MatrixMvPolynomialCondition n K} (hy : IsNilpotent (ad L K y)) : PureShimura.L.MvPolynomialIsHomogeneousCondition L (IsNilpotent.exp (ad L K y)) := by
  let D := LieDerivation.ad K (LieDerivationCarrier L K) (y : LieDerivationCarrier L K)
  have e : ∀ z : MatrixMvPolynomialCondition n K, (D : Module.End K (LieDerivationCarrier L K)) z = ad L K y *ᵥ z := fun z => by
    first
    | exact (LieDerivation.ad_apply_apply K (LieDerivationCarrier L K) y z).trans rfl
    | (rw [LieDerivation.coeFn_coe]; exact (LieDerivation.ad_apply_apply K (LieDerivationCarrier L K) y z).trans rfl)
    | (simp only [D, LieDerivation.coeFn_coe, LieDerivation.ad_apply_apply]; rfl)
  have hp : ∀ (k : ℕ) (z : MatrixMvPolynomialCondition n K), ((D : Module.End K (LieDerivationCarrier L K)) ^ k) z = (ad L K y ^ k) *ᵥ z := by
    intro k
    induction k with
    | zero => intro z; rw [pow_zero, pow_zero, one_mulVec]; rfl
    | succ k ih => intro z; rw [pow_succ', pow_succ', ← mulVec_mulVec, ← ih]; exact e _
  have hD : IsNilpotent (D : Module.End K (LieDerivationCarrier L K)) := by
    obtain ⟨k, hk⟩ := hy
    exact ⟨k, LinearMap.ext fun (z : MatrixMvPolynomialCondition n K) => (hp k z).trans (by rw [hk, zero_mulVec]; rfl)⟩
  have hk := powEqZero_18 hy
  have hexpImpl : ∀ z : MatrixMvPolynomialCondition n K, (IsNilpotent.exp (D : Module.End K (LieDerivationCarrier L K))) z = IsNilpotent.exp (ad L K y) *ᵥ z := by
    intro z
    have hValueEqZero_19 : (D : Module.End K (LieDerivationCarrier L K)) ^ n = 0 := LinearMap.ext fun (w : MatrixMvPolynomialCondition n K) => (hp n w).trans (by rw [hk, zero_mulVec]; rfl)
    rw [IsNilpotent.exp_eq_sum hk, IsNilpotent.exp_eq_sum hValueEqZero_19, Matrix.sum_mulVec]
    refine (show ∀ (s : Finset ℕ) (F : ℕ → Module.End K (LieDerivationCarrier L K)), (∑ i ∈ s, F i) z = ∑ i ∈ s, F i z from
      fun s F => by
        first
        | exact LinearMap.sum_apply s F z
        | simp only [LinearMap.coeFn_sum, Finset.sum_apply]) _ _ |>.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec, ← hp i z]
    rfl
  intro x
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have hx : ∀ w : MatrixMvPolynomialCondition n K, (D.exp hD) w = IsNilpotent.exp (ad L K y) *ᵥ w := fun w =>
    (LieDerivation.exp_map_apply D hD w).trans (hexpImpl w)
  have hl := (D.exp hD).map_lie (@id (LieDerivationCarrier L K) x) (@id (LieDerivationCarrier L K) (Pi.single j 1))
  exact (hx (⁅@id (LieDerivationCarrier L K) x, @id (LieDerivationCarrier L K) (Pi.single j 1)⁆ : LieDerivationCarrier L K)).symm.trans
    (hl.trans (congrArg₂ (fun p q : MatrixMvPolynomialCondition n K => ad L K p *ᵥ q) (hx x) (hx (Pi.single j 1))))

end isNilpotentInProof_23


section isNilpotentInProof_24
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K]

def isNilpotentExp_2 {y : MatrixMvPolynomialCondition n K} (hy : IsNilpotent (ad L K y)) : GL (Fin n) K :=
  ⟨IsNilpotent.exp (ad L K y), IsNilpotent.exp (-ad L K y), IsNilpotent.exp_mul_exp_neg_self hy,
    IsNilpotent.exp_neg_mul_exp_self hy⟩

theorem gMembership_15 {y : MatrixMvPolynomialCondition n K} (hy : IsNilpotent (ad L K y)) {g : GL (Fin n) K}
    (hg : g.1 = IsNilpotent.exp (ad L K y)) : g ∈ G L K := by
  have hy' : IsNilpotent (ad L K (-y)) := by rw [PureShimura.L.matrixMapNegEq]; exact hy.neg
  have hinv : (g⁻¹ : GL (Fin n) K).1 = IsNilpotent.exp (ad L K (-y)) := by
    rw [PureShimura.L.matrixMapNegEq]
    exact Units.inv_eq_of_mul_eq_one_right (by rw [hg]; exact IsNilpotent.exp_mul_exp_neg_self hy)
  refine Subgroup.mem_inf.2 ⟨(Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩, (Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩⟩
  · show PureShimura.L.MvPolynomialIsHomogeneousCondition L g.1
    rw [hg]; exact isNilpotentExp_3 hy
  · show PureShimura.L.MvPolynomialIsHomogeneousCondition L (g⁻¹ : GL (Fin n) K).1
    rw [hinv]; exact isNilpotentExp_3 hy'
  · rw [Submonoid.mem_centralizer_iff]
    intro w hw
    rw [hg]; exact commuteIsNilpotent hy (hw y)
  · rw [Submonoid.mem_centralizer_iff]
    intro w hw
    rw [hinv]; exact commuteIsNilpotent hy' (hw (-y))

def toFunMapOne_3 (k : GL (Fin n) K) : FlipCondition n K →+* FlipCondition n K where
  toFun M := k.1 * M * (k⁻¹ : GL (Fin n) K).1
  map_one' := by rw [mul_one, Units.mul_inv]
  map_mul' M N := by
    show k.1 * (M * N) * (k⁻¹ : GL (Fin n) K).1 =
      (k.1 * M * (k⁻¹ : GL (Fin n) K).1) * (k.1 * N * (k⁻¹ : GL (Fin n) K).1)
    rw [show (k.1 * M * (k⁻¹ : GL (Fin n) K).1) * (k.1 * N * (k⁻¹ : GL (Fin n) K).1) =
      k.1 * M * ((k⁻¹ : GL (Fin n) K).1 * k.1) * N * (k⁻¹ : GL (Fin n) K).1 by simp only [mul_assoc],
      Units.inv_mul, mul_one]
    simp only [mul_assoc]
  map_zero' := by simp
  map_add' M N := by simp [mul_add, add_mul]

end isNilpotentInProof_24

theorem subgroupClosureLe : MvPolynomialSubgroupCondition_2 := by
  intro c
  refine ⟨c, fun n L K _ _ v b ok => ?_⟩
  obtain ⟨b1Impl, hf⟩ := oneLeFactorial_3 v L ok
  have b0Impl : (0 : ℝ) ≤ b := by linarith
  refine ⟨(Subgroup.closure_le _).2 ?_, ?_, ?_⟩
  · rintro g ⟨y, hn, hg⟩
    exact gMembership_15 hn hg
  · rintro y g k ⟨hn, hg⟩ hk
    have sumBound : ad L K (k.1 *ᵥ y) = toFunMapOne_3 k (ad L K y) := hk.singleIdentity_3 k.mul_inv y
    refine ⟨by rw [sumBound]; exact hn.map (toFunMapOne_3 k), ?_⟩
    rw [sumBound, ← IsNilpotent.map_exp hn (toFunMapOne_3 k), ← hg]
    rfl
  · intro y hy
    refine ⟨isNilpotentExp_2 hy, ⟨hy, rfl⟩, ⟨by rw [PureShimura.L.matrixMapNegEq]; exact hy.neg, ?_⟩, ?_⟩
    · show IsNilpotent.exp (-ad L K y) = _
      rw [PureShimura.L.matrixMapNegEq]
    intro r tendstoGtAtTop normLeC hr
    have hA := matrixInProof_368 v L tendstoGtAtTop hr
    show matrixInProof_25 v (b ^ c * r) (IsNilpotent.exp (ad L K y) - 1)
    rw [IsNilpotent.exp_eq_sum (powEqZero_18 hy)]
    have hn2 := ok.1
    rcases n with _ | m
    · intro i; exact i.elim0
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
    refine Finset.sum_induction _ (matrixInProof_25 v (b ^ c * r)) (fun _ _ p q => p.add q)
      (fun _ _ => by simpa using mul_nonneg (pow_nonneg b0Impl c) tendstoGtAtTop) fun i hi => ?_
    have hi' : i + 1 ≤ c := by have := Finset.mem_range.1 hi; omega
    have hq : v.ν ((((i + 1).factorial : ℚ)⁻¹ : ℚ) : K) ≤ b := by
      rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀]
      have h1 := hf (i + 1) (by omega)
      have hp : 0 < v.ν ((i + 1).factorial : K) := by
        by_contra hh; push_neg at hh; nlinarith [v.ν.nonneg ((i + 1).factorial : K)]
      calc (v.ν ((i + 1).factorial : K))⁻¹ = (v.ν ((i + 1).factorial : K))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (v.ν ((i + 1).factorial : K))⁻¹ * (b * v.ν ((i + 1).factorial : K)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
        _ = b := by field_simp
    refine matrixInProof_549 (matrixInProof_573 hq b0Impl (matrixInProof_599 tendstoGtAtTop hA (i + 1))) ?_
    calc b * r ^ (i + 1) = b * r ^ i * r := by ring
      _ ≤ b * b ^ i * r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tendstoGtAtTop normLeC i) b0Impl) tendstoGtAtTop
      _ = b ^ (i + 1) * r := by ring
      _ ≤ b ^ c * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b1Impl hi') tendstoGtAtTop

end PureShimura.AdicIndexBounds
