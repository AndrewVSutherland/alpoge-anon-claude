import P.PureShimuraVarieties.GeneralPosition.YU
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.PureShimuraVarieties.ShimuraDatumOperations.ApplyMulVecLinApply
import P.MumfordTateHeights.ThetaFunctions.LinearCombinationTraceSingleMul

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition
open Matrix PureShimura.L PureShimura.Dt
open PureShimura.TorCondition (castInProof)
open ThetaFunctions (isAlgebraicIff)
variable {n : ℕ} {U V W : CoeffConstantZeroCondition n} {X Y : ℕ}

theorem isPullbackSpec (p : Polynomial ℕ) : ∃ c, ∀ x, p.eval x ≤ (x + 2) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, fun x => ?_⟩
    have := (ha x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have := (hb x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [Polynomial.eval_add, pow_succ, mul_add]
    omega
  | monomial k a =>
    refine ⟨a + k, fun x => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left (by omega) k)

theorem mono (h : SubmoduleSpanCondition U X) (l : X ≤ Y) : SubmoduleSpanCondition U Y := le_trans h (Submodule.span_mono
  fun _ ⟨m, a, e, b⟩ => ⟨m, a, e, fun i => (b i).trans (Int.ofNat_le.2 l)⟩)
theorem submoduleEqTop (h : SubmoduleSpanCondition U X) (k : SubmoduleSpanCondition V X) : SubmoduleSpanCondition (U ⊔ V) X :=
  sup_le (le_trans h (Submodule.span_mono fun _ m => ⟨Submodule.mem_sup_left m.1, m.2⟩))
    (le_trans k (Submodule.span_mono fun _ m => ⟨Submodule.mem_sup_right m.1, m.2⟩))
theorem adjoinEqTop (h : SubmoduleSpanCondition U X) (k : ∀ a, zeroLocusGt a ∈ U → (∀ i, |a i| ≤ X) → zeroLocusGt a ∈ W) : U ≤ W :=
  le_trans h (Submodule.span_le.2 (by rintro _ ⟨m, a, rfl, b⟩; exact k a m b))
theorem valuationLePow {f g : Fin n → ℤ} {a b : ℕ} (hf : ∀ i, |f i| ≤ a) (hg : ∀ i, |g i| ≤ b) : |∑ i, f i * g i| ≤ (n * (a * b) : ℕ) := by
  have := ThetaFunctions.Z.sumLeCard_3 (f := f) (g := g) (a := a) (b := b) (fun i => by exact_mod_cast hf i) fun i => by exact_mod_cast hg i
  rw [Fintype.card_fin] at this
  exact_mod_cast this

def CutOutInWeightImpl (U : CoeffConstantZeroCondition n) (X : ℕ) : Prop := ∃ S : Set (MatrixMvPolynomialCondition n ℤ), (∀ s ∈ S, ∀ i, |s i| ≤ X) ∧ ∀ x, x ∈ U ↔ ∀ s ∈ S, x ⬝ᵥ zeroLocusGt s = 0
theorem cardEqLinearMap (n : ℕ) : ∃ c, ∀ (W : CoeffConstantZeroCondition n) X, CutOutInWeightImpl W X → SubmoduleSpanCondition W ((X + 2) ^ c) := by
  obtain ⟨c, H⟩ := ThetaFunctions.Z.z1Impl (Fin n)
  refine ⟨c, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : FlipCondition n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (zeroLocusGt s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ ThetaFunctions.matrixInProof_78 _ from fun _ => ThetaFunctions.Z.traceEqZero_3 (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (isAlgebraicIff z) (zeroLocusGt s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩
def inlIdentity_2 (x : MatrixMvPolynomialCondition n ℚ) : CoeffConstantZeroCondition n := LinearMap.ker (dotProductBilin ℚ ℚ x)
theorem aevalEqRange (n : ℕ) : ∃ c, ∀ (V : CoeffConstantZeroCondition n) X, SubmoduleSpanCondition V X → CutOutInWeightImpl V ((X + 2) ^ c) := by
  obtain ⟨c, H⟩ := cardEqLinearMap n
  refine ⟨c, fun V X h => ?_⟩
  have m : ∀ w, w ∈ ⨅ x ∈ V, inlIdentity_2 x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | zeroLocusGt a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (adjoinEqTop (W := inlIdentity_2 w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (zeroLocusGt a ∈ ⨅ x ∈ V, inlIdentity_2 x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (adjoinEqTop (W := inlIdentity_2 x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))

variable {D : Dt}
theorem matrixSumApplyEq (a : MatrixMvPolynomialCondition D.n ℤ) : ad D.L ℚ (zeroLocusGt a) = isAlgebraicIff (ad D.L ℤ a) := by
  ext p q
  simp only [ad, zeroLocusGt, isAlgebraicIff, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem submoduleIffMul {U V : CoeffConstantZeroCondition D.n} {z : MatrixMvPolynomialCondition D.n ℚ} : z ∈ matrixInProof_96 D U V ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z ∈ V := by
  simp only [matrixInProof_96, Submodule.mem_iInf]; rfl
theorem mulBoundInProof_165 (D : Dt) : ∃ C : ℕ, ∀ (a : MatrixMvPolynomialCondition D.n ℤ) (X : ℕ), (∀ i, |a i| ≤ X) → ∀ i j, |ad D.L ℤ a i j| ≤ (D.n * (X * C) : ℕ) := by
  obtain ⟨C, h⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n × Fin D.n => (D.L.c p.1 p.2.1 p.2.2).natAbs
  refine ⟨C, fun a X b i j => ?_⟩
  rw [ad, Matrix.sum_apply]
  exact valuationLePow b fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h (l, i, j)))

theorem den (D : Dt) : ∃ C c : ℕ, ∀ U X y, SubmoduleSpanCondition U X → D.SubSubmoduleCondition U y →
    ∃ N ≤ (D.n * (X * C) + 2) ^ c * (isKillingDistinct D.L ℤ).det.natAbs ^ 2, D.MatrixSubmoduleCondition U N := by
  obtain ⟨C, hC⟩ := mulBoundInProof_165 D
  obtain ⟨c, H⟩ := ThetaFunctions.Z.z1Impl (Fin D.n)
  refine ⟨C, c, fun U X y h o => ?_⟩
  obtain ⟨N, ⟨inlInr_2, d⟩, b⟩ := (H (U.map (matrixInProof_14 D.L ℚ)) (D.n * (X * C) : ℕ) (Nat.cast_nonneg _) (Submodule.map_le_iff_le_comap.2
    (adjoinEqTop h fun a m b => Submodule.subset_span ⟨⟨_, m, rfl⟩, _, matrixSumApplyEq a, fun i j => by exact_mod_cast hC a X b i j⟩))).2 (by
      rintro _ ⟨w, m, rfl⟩ k
      rw [TorCondition.wEqZero o m fun a q => (traceIdentity _ _).trans (k _ ⟨a, q, rfl⟩), map_zero])
  have mvPolynomialInProof : ((isKillingDistinct D.L ℤ).det : ℚ) ≠ 0 := (Int.cast_det _).trans_ne (detNeZero (R := ℚ) D.mem)
  refine ⟨N * _, Nat.mul_le_mul_right _ (by exact_mod_cast b),
    mul_pos inlInr_2 (pow_pos (Int.natAbs_pos.2 (Int.cast_ne_zero.1 mvPolynomialInProof)) 2), fun a => ?_⟩
  obtain ⟨B, ⟨w, m, e⟩, k⟩ := d (ad D.L ℤ a)
  have e1 : zeroLocusGt (fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) = isAlgebraicIff (isKillingDistinct D.L ℤ) *ᵥ w := funext fun i => by
    have := traceIdentity (L := D.L) (zeroLocusGt (Pi.single i 1)) w
    rw [matrixSumApplyEq, matrixIdentity_13 w, e, ThetaFunctions.Z.traceIdentity_16, show zeroLocusGt (Pi.single i 1) = Pi.single i 1 from funext fun j => by
      simp [zeroLocusGt, Pi.single_apply], single_one_dotProduct] at this
    exact this.symm
  have e2 : zeroLocusGt (((isKillingDistinct D.L ℤ).det • (isKillingDistinct D.L ℤ).adjugate) *ᵥ fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) =
      ((isKillingDistinct D.L ℤ).det : ℚ) ^ 2 • w := by
    have := congrArg (Int.castRingHom ℚ).mapMatrix (smul_mul_assoc (isKillingDistinct D.L ℤ).det (isKillingDistinct D.L ℤ).adjugate (isKillingDistinct D.L ℤ))
    rw [adjugate_mul, map_mul, map_zsmul _ _ (_ • 1), map_zsmul _ _ 1, map_one] at this
    rw [castInProof, e1, mulVec_mulVec]
    refine (congrArg (· *ᵥ w) this).trans ?_
    simp only [smul_mulVec, one_mulVec, pow_two, mul_smul, Int.cast_smul_eq_zsmul]
  refine ⟨_, e2 ▸ U.smul_mem _ m, fun x q => ?_⟩
  have := k _ ⟨x, q, rfl⟩
  rw [← matrixSumApplyEq, ← e, matrixIdentity_13, ← map_smul, ← map_sub, ← matrixIdentity_13, ← matrixIdentity_13, ← traceIdentity] at this
  rw [e2, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm, mul_smul, ← smul_sub, smul_dotProduct,
    this, smul_zero]

open Polynomial in
theorem smImpl : MatrixCondition_3 := fun D => by
  obtain ⟨a, ha⟩ := cardEqLinearMap D.n
  obtain ⟨b, hb⟩ := aevalEqRange D.n
  obtain ⟨e, he⟩ := mulBoundInProof_165 D
  obtain ⟨f, g, hd⟩ := den D
  obtain ⟨c, H⟩ := isPullbackSpec ((C D.n * (Polynomial.X * C f) + 2) ^ g * C ((isKillingDistinct D.L ℤ).det.natAbs ^ 2) + ((Polynomial.X + 2) ^ b + 2) ^ a +
    (C D.n * ((Polynomial.X + 2) ^ b * (C D.n * (Polynomial.X * C e))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H
  refine ⟨c, fun U X h => ⟨fun y o => (hd U X y h o).imp fun N k => ⟨by have := H X; omega, k.2⟩, fun V h' => ?_⟩⟩
  obtain ⟨S, s1, s2⟩ := hb U X h
  obtain ⟨T, t1, t2⟩ := hb V X h'
  refine ⟨mono (ha _ ((X + 2) ^ b) ⟨S ∪ T, fun s m => m.elim (s1 s) (t1 s), fun x => ?_⟩) (by have := H X; omega),
    mono (ha _ (D.n * ((X + 2) ^ b * (D.n * (X * e)))) ⟨Set.image2 (fun s a => s ᵥ* ad D.L ℤ a) T
      {a | zeroLocusGt a ∈ U ∧ ∀ i, |a i| ≤ X}, ?_, fun z => ?_⟩) (by have := H X; omega)⟩
  · rw [Submodule.mem_inf, s2, t2, Set.forall_mem_union]
  · rintro _ ⟨s, m, a, q, rfl⟩ i
    exact valuationLePow (t1 s m) fun l => he a X q.2 l i
  · have : ∀ s a, z ⬝ᵥ zeroLocusGt (s ᵥ* ad D.L ℤ a) = (ad D.L ℚ (zeroLocusGt a) *ᵥ z) ⬝ᵥ zeroLocusGt s := fun s a => by
      rw [← mulVec_transpose, castInProof, dotProduct_mulVec, ← mulVec_transpose, matrixSumApplyEq]
      rfl
    simp only [submoduleIffMul, Set.forall_mem_image2, this]
    refine ⟨fun k s m a q => (t2 _).1 (k _ q.1) s m, fun k x q => ?_⟩
    rw [mulVecDotProductEq]
    exact neg_mem (adjoinEqTop (W := V.comap (ad D.L ℚ z).mulVecLin) h (fun a p r => by
      rw [Submodule.mem_comap, mulVecLin_apply, mulVecDotProductEq]; exact neg_mem ((t2 _).2 fun s m => k s m a ⟨p, r⟩)) q)

end PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition
