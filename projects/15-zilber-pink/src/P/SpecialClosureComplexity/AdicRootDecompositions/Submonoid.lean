import P.SpecialClosureComplexity.AdicCongruenceSubgroups.IndexDivisors
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.RangeIdentity
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights
import P.PureShimuraVarieties.HermitianSymmetricDomains.ExpMembership

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.NormNatCastEqOneIffPadicTheory
open Matrix L
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2)
open W (aevalIff_2 IsStarProjectionCondition)
section
variable {n : ℕ} {L : LieLattice n} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g z : FlipCondition n R}
theorem algebraMapIdentity_2 (x : MatrixMvPolynomialCondition n R) : (ad L R x).map f = ad L S (f ∘ x) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem mapMatrixIdentity_10 {a b : Type} [Fintype b] (g : Matrix a b R) (x : b → R) : f ∘ (g *ᵥ x) = g.map f *ᵥ (f ∘ x) :=
  funext fun i => f.map_mulVec g x i
theorem singleIdentity_64 (i : Fin n) : ad L R (Pi.single i 1) = (L.c i).map Int.cast := by simp [ad, Pi.single_apply, ite_smul]
theorem mapMatrixInProof (h : MvPolynomialIsHomogeneousCondition L g) : MvPolynomialIsHomogeneousCondition L (g.map f) := fun x => by
  have e : ∀ i, g.map f * matrixInProof_14 L S (Pi.single i 1) = matrixInProof_14 L S (g.map f *ᵥ Pi.single i 1) * g.map f := fun i => by
    have := congrArg (·.map f) (h (Pi.single i 1))
    simp only [Matrix.map_mul, algebraMapIdentity_2, mapMatrixIdentity_10] at this
    rwa [show f ∘ Pi.single i 1 = (Pi.single i 1 : MatrixMvPolynomialCondition n S) from funext fun k => by simp [Pi.single_apply]] at this
  rw [matrixIdentity_13, matrixIdentity_13, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem aevalInProof_4 (i : Function.Injective f) (h : MvPolynomialIsHomogeneousCondition L (g.map f)) : MvPolynomialIsHomogeneousCondition L g := fun x => map_injective i (by
  simp only [Matrix.map_mul, algebraMapIdentity_2, mapMatrixIdentity_10]; exact h _)
theorem mulIffCast : (∀ x, z * ad L R x = ad L R x * z) ↔ ∀ i, z * (L.c i).map Int.cast = (L.c i).map Int.cast * z :=
  ⟨fun h i => by rw [← singleIdentity_64]; exact h _, fun h x => by
    simp only [ad, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]⟩
theorem sumGt_5 (h : ∀ x, z * ad L R x = ad L R x * z) : ∀ x, z.map f * ad L S x = ad L S x * z.map f := mulIffCast.2 fun i => by
  rw [show (L.c i).map (Int.cast : ℤ → S) = ((L.c i).map Int.cast).map f from Matrix.ext fun _ _ => (map_intCast f _).symm,
    ← Matrix.map_mul, mulIffCast.1 h, Matrix.map_mul]
theorem mulIdentity_394 (h : ∀ x, z * ad L R x = ad L R x * z) (a : MatrixMvPolynomialCondition n R) : ad L R (z *ᵥ a) = z * ad L R a := mvPolynomialIdentity_4 fun u y => by
  rw [mulVecDotProductEq, mulVec_mulVec, ← h y, ← mulVec_mulVec, mulVecDotProductEq y a, mulVec_neg, neg_neg, mulVec_mulVec]
theorem mulIdentity_590 (h : ∀ x, z * ad L R x = ad L R x * z) : zᵀ * isKillingDistinct L R = isKillingDistinct L R * z := mvPolynomialIdentity_4 fun u y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, traceIdentity, traceIdentity, mulIdentity_394 h, mulIdentity_394 h, h, mul_assoc]
end
section
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {v : Val K} {r s b : ℝ} {g k : GL (Fin n) K} {ι κ : Type}
theorem iffSubmoduleMemIInf : g ∈ G L K ↔ MvPolynomialIsHomogeneousCondition L g.1 ∧ ∀ z ∈ cenImpl L K, z * g.1 = g.1 * z :=
  ⟨fun h => ⟨((Submonoid.mem_units_iff _ _).1 h.1).1, ((Submonoid.mem_units_iff _ _).1 h.2).1⟩, fun h =>
    ⟨(Submonoid.mem_units_iff _ _).2 ⟨h.1, h.1.fderivIdentity g.mul_inv⟩, (Submonoid.mem_units_iff _ _).2
      ⟨h.2, fun z a => Commute.units_inv_right (h.2 z a)⟩⟩⟩
theorem matrixInProof_185 {A : Matrix ι κ K} (a : matrixInProof_25 v r A) (h : r ≤ s) : matrixInProof_25 v s A := fun i j => (a i j).trans h
theorem matrixInProof_212 {A : Matrix ι κ K} (a : matrixInProof_25 v r A) : matrixInProof_25 v r (-A) := fun i j => (v.ν.map_neg _).trans_le (a i j)
theorem matrixInProof_558 [Finite κ] {A : FlipCondition n K} {X Y : Matrix (Fin n) κ K} (a : matrixInProof_25 v r (A - 1)) (tendstoGtAtTop : 0 ≤ r) (r1 : r < 1) (e : A * X = Y)
    (y : matrixInProof_25 v s Y) : matrixInProof_25 v s X := fun i j => by
  haveI : Nonempty (Fin n × κ) := ⟨(i, j)⟩
  obtain ⟨⟨p, q⟩, m⟩ := Finite.exists_max fun x : Fin n × κ => v.ν (X x.1 x.2)
  have o := v.ν.nonneg (X p q)
  have t : matrixInProof_25 v (max s (r * v.ν (X p q))) (Y + -((A - 1) * X)) := (matrixInProof_185 y le_sup_left).add
    (matrixInProof_212 (matrixInProof_185 (a.mul (fun i j => m (i, j)) tendstoGtAtTop o) le_sup_right))
  rw [Matrix.sub_mul, Matrix.one_mul, e, neg_sub, add_sub_cancel] at t
  exact (m (i, j)).trans ((le_max_iff.1 (t p q)).elim id fun c => le_trans (by nlinarith) ((v.ν.nonneg _).trans (y i j)))
theorem kMembership_15 (h : k ∈ mvPolynomialInProof_23 L v r) : k ∈ G L K := h.1
theorem submonoidMemUnitsIff (h : k ∈ mvPolynomialInProof_23 L v r) : Bd v 1 k := ⟨((Submonoid.mem_units_iff _ _).1 h.2).1.1, ((Submonoid.mem_units_iff _ _).1 h.2).2.1⟩
theorem matrixInProof_831 (h : k ∈ mvPolynomialInProof_23 L v r) (tendstoGtAtTop : 0 ≤ r) : matrixInProof_25 v r (k.1 - 1) :=
  matrixInProof_185 ((Submonoid.mem_units_iff _ _).1 h.2).1.2 (abs_of_nonneg tendstoGtAtTop).le
theorem matrixInProof_680 {A : FlipCondition n K} (p : matrixInProof_25 v r (A - 1)) (r1 : r ≤ 1) : matrixInProof_25 v 1 A := by simpa using (matrixInProof_185 p r1).add matrixMatrix_2
theorem pullIffSubring (tendstoGtAtTop : 0 ≤ r) (r1 : r ≤ 1) (a : k ∈ G L K) (p : matrixInProof_25 v r (k.1 - 1)) (q : matrixInProof_25 v 1 k⁻¹.1) : k ∈ mvPolynomialInProof_23 L v r :=
  ⟨a, (Submonoid.mem_units_iff _ _).2 ⟨⟨matrixInProof_680 p r1, matrixInProof_185 p (le_abs_self r)⟩, q, by
    have := q.mul (matrixInProof_212 p) one_pos.le tendstoGtAtTop
    rw [neg_sub, mul_sub, mul_one, k.inv_mul, one_mul] at this
    exact matrixInProof_185 this (le_abs_self r)⟩⟩
theorem mvPolynomialBound_7 (tendstoGtAtTop : 0 ≤ r) (h : r ≤ s) (s1 : s ≤ 1) : mvPolynomialInProof_23 L v r ≤ mvPolynomialInProof_23 L v s := fun _ a =>
  pullIffSubring (tendstoGtAtTop.trans h) s1 (kMembership_15 a) (matrixInProof_185 (matrixInProof_831 a tendstoGtAtTop) h) (submonoidMemUnitsIff a).2
theorem mulMemMvPolynomial_2 (a : g ∈ G L K) (p : Bd v b g) (b0Impl : 0 ≤ b) (h : k ∈ mvPolynomialInProof_23 L v r) (tendstoGtAtTop : 0 ≤ r) (e : b * r * b ≤ s) (s1 : s ≤ 1) :
    g⁻¹ * k * g ∈ mvPolynomialInProof_23 L v s := by
  have t : ∀ k ∈ mvPolynomialInProof_23 L v r, matrixInProof_25 v s ((g⁻¹ * k * g).1 - 1) := fun k h => by
    have := (p.2.mul (matrixInProof_831 h tendstoGtAtTop) b0Impl tendstoGtAtTop).mul p.1 (mul_nonneg b0Impl tendstoGtAtTop) b0Impl
    rw [mul_sub, sub_mul, mul_one, g.inv_mul] at this
    exact matrixInProof_185 this e
  refine pullIffSubring (le_trans (by positivity) e) s1 (mul_mem (mul_mem (inv_mem a) (kMembership_15 h)) a) (t k h) ?_
  rw [show (g⁻¹ * k * g)⁻¹ = g⁻¹ * k⁻¹ * g by group]
  exact matrixInProof_680 (t _ (inv_mem h)) s1
theorem cardInProof_3 (p : Bd v r g) (q : Bd v s k) (tendstoGtAtTop : 0 ≤ r) (s0 : 0 ≤ s) : Bd v (r * s) (g * k) :=
  ⟨p.1.mul q.1 tendstoGtAtTop s0, mul_comm s r ▸ q.2.mul p.2 s0 tendstoGtAtTop⟩
theorem castMatrixLinearCombination (p : Bd v r g) : Bd v r g⁻¹ := ⟨p.2, p.1⟩
variable [CharZero K]
theorem mulIdentity_468 {J : MatrixMvPolynomialCondition n ℝ} (hJImpl : J ∈ pts L) {a c : FlipCondition n K} (p : a ∈ cenImpl L K) (q : c ∈ cenImpl L K) : a * c = c * a :=
  ((isUnit_iff_isUnit_det _).2 (detNeZero hJImpl).isUnit).mul_left_cancel (by
    rw [← mulIdentity_590 (z := a * c) fun x => by rw [mul_assoc, q, ← mul_assoc, p, mul_assoc], transpose_mul, mul_assoc, mulIdentity_590 p,
      ← mul_assoc, mulIdentity_590 q, mul_assoc])
theorem generalLinearGroupMembership {g : subalgebraInProof_2 n} (h : g ∈ G L ℚ) : GeneralLinearGroup.map (Rat.castHom K) g ∈ G L K :=
  iffSubmoduleMemIInf.2 ⟨mapMatrixInProof _ (iffSubmoduleMemIInf.1 h).1, fun z a => Matrix.ext fun i j => sub_eq_zero.1 <| (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    have u : ∀ (q : ℚ) x, φ (q * x) = q * φ x := fun q x => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
    have p : ∀ A : FlipCondition n ℚ, (A.map (Rat.castHom K) * z).map φ = A * z.map φ ∧ (z * A.map (Rat.castHom K)).map φ = z.map φ * A := fun A =>
      ⟨Matrix.ext fun i j => by simp [mul_apply, u], Matrix.ext fun i j => by simp [mul_apply, mul_comm (z _ _), mul_comm (φ _), u]⟩
    have := (iffSubmoduleMemIInf.1 h).2 (z.map φ) fun x => by rw [← (p _).1, ← (p _).2, algebraMapIdentity_2, a]
    rw [← (p _).1, ← (p _).2] at this
    rw [map_sub]
    exact sub_eq_zero.2 (congrFun₂ this i j)⟩
end
theorem matrixCast_5 {ι κ : Type} {l : ℕ} [Fact l.Prime] (c : ℚ) (B : Matrix ι κ ℤ) :
    matrixInProof_25 (subIffIdeal l) ‖(c : ℚ_[l])‖ ((c • B.map Int.cast : Matrix ι κ ℚ).map (Rat.castHom _)) := fun i j => by
  change ‖((c * (B i j : ℚ) : ℚ) : ℚ_[l])‖ ≤ _
  rw [Rat.cast_mul, norm_mul, Rat.cast_intCast]
  exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)
theorem matrixIff_3 {ι κ : Type} {A : Matrix ι κ ℚ} (c : ℚ) (c0 : c ≠ 0) {r : PrImpl → ℝ} (e : ∀ l : PrImpl, ‖(c : ℚ_[l])‖ = r l) :
    (∀ l : PrImpl, matrixInProof_25 (subIffIdeal l) (r l) (A.map (Rat.castHom _))) ↔ ∃ B : Matrix ι κ ℤ, c • B.map Int.cast = A := by
  refine ⟨fun h => ⟨fun i j => (A i j / c).num, Matrix.ext fun i j => ?_⟩, fun ⟨B, h⟩ l => h ▸ e l ▸ matrixCast_5 c B⟩
  have : (A i j / c).den = 1 := Nat.eq_one_iff_not_exists_prime_dvd.2 fun p a => a.coprime_iff_not_dvd.1
    (@denCoprime p ⟨a⟩ _ (by
      rw [Rat.cast_div, norm_div]; exact div_le_one_of_le₀ ((h ⟨p, a⟩ i j).trans_eq (e ⟨p, a⟩).symm) (norm_nonneg _)))
  change c * ((A i j / c).num : ℚ) = _
  rw [(Rat.den_eq_one_iff _).1 this, mul_div_cancel₀ _ c0]
section
variable {n : ℕ} {g : subalgebraInProof_2 n} {M : ℕ}
theorem castHomIdentity_4 {K : Type} [Field K] [CharZero K] (A : FlipCondition n ℚ) : A.map (Rat.castHom K) - 1 = (A - 1).map (Rat.castHom K) := by
  have := (Rat.castHom K).mapMatrix.map_sub A 1
  rw [map_one] at this
  exact this.symm
theorem detIff (m : 0 < M) : (∀ l : PrImpl, Bd (subIffIdeal l) ‖(M : ℚ_[l])‖⁻¹ (existsCastSubmatrix l g)) ↔ MvPolynomialIsHomogeneousCondition_2 M g.1 := by
  have m0 : (M : ℚ) ≠ 0 := by positivity
  have t := fun A : FlipCondition n ℚ => matrixIff_3 (A := A) (M : ℚ)⁻¹ (inv_ne_zero m0) (r := fun l => ‖(M : ℚ_[l])‖⁻¹) fun l => by simp
  simp only [inv_smul_eq_iff₀ m0] at t
  refine (forall_and.trans ((t g.1).and (t g⁻¹.1))).trans ?_
  rw [MvPolynomialIsHomogeneousCondition_2, ← coe_units_inv]
  exact ⟨fun ⟨⟨A, a⟩, B, b⟩ => ⟨m, ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero, A, B, a, b⟩, fun ⟨_, _, A, B, a, b⟩ => ⟨⟨A, a⟩, B, b⟩⟩
theorem existsNumDen (g : subalgebraInProof_2 n) : ∃ N, MvPolynomialIsHomogeneousCondition_2 N g.1 := by
  have e : ∀ (z : FlipCondition n ℚ) (k : ℕ), SubgroupZModCondition.isAlgebraicIff ((k : ℤ) • z.num) = ((k * z.den : ℕ) : ℚ) • z := fun z k => Matrix.ext fun i j => by
    have d : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_ne_zero
    rw [Matrix.smul_apply, ← z.num_div_den, smul_eq_mul, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ d]
    exact (Int.cast_mul _ _).trans (by rw [Int.cast_natCast])
  exact ⟨_, Nat.pos_of_ne_zero (mul_ne_zero g.1⁻¹.den_ne_zero g.1.den_ne_zero), ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero,
    _, _, e _ _, mul_comm g.1.den _ ▸ e _ _⟩
theorem matrixCastHom {q l : ℕ} [Fact l.Prime] {α : FlipCondition n ℚ} (h : SubgroupZModCondition.Eqv q M α 1) (c : l.Coprime q) :
    matrixInProof_25 (subIffIdeal l) ‖(M : ℚ_[l])‖ (α.map (Rat.castHom _) - 1) := by
  obtain ⟨j, A, e⟩ := h
  have q0 : (q : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by rintro h; simp [Nat.cast_eq_zero.1 h, (Fact.out : l.Prime).ne_one] at c)
  rw [castHomIdentity_4, (eq_inv_smul_iff₀ q0).2 e, smul_smul]
  exact matrixInProof_185 (matrixCast_5 _ A) (by simp [Padic.norm_natCast_eq_one_iff.2 c])
theorem aevalIffIdentity {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (x : MatrixMvPolynomialCondition c ℝ) :
    aevalIff_2 (α * β) x = aevalIff_2 α (aevalIff_2 β x) := (congrArg (· *ᵥ x) (mulIdentity_4 α β)).trans (mulVec_mulVec _ _ _).symm
theorem aevalIffEqY_2 (x : MatrixMvPolynomialCondition n ℝ) : aevalIff_2 1 x = x := (congrArg (· *ᵥ x) matrixEqOne).trans (one_mulVec x)
theorem aevalIffEqArithmeticAction_3 (γ : memPts n) (x : MatrixMvPolynomialCondition n ℝ) : aevalIff_2 (existsIsUnitFactorial γ).1 x = arithmeticAction γ x := congrArg (· *ᵥ x) (Matrix.ext fun _ _ => Rat.cast_intCast _)
end
variable {D : Dt} {g : subalgebraInProof_2 D.n} {M : ℕ}
theorem aMembership_38 (p : ℕ) [Fact p.Prime] (p3Impl : 3 ≤ p) (h : MvPolynomialIsHomogeneousCondition D.L g.1) (a : matrixInProof_25 (subIffIdeal p) ‖(p : ℚ_[p])‖ ((existsCastSubmatrix p g).1 - 1)) : g ∈ G D.L ℚ := by
  have c : ∀ z, z ∈ Subalgebra.centralizer ℚ (Set.range (ad D.L ℚ)) ↔ z ∈ cenImpl D.L ℚ := fun z =>
    ⟨fun a x => (a _ ⟨x, rfl⟩).symm, fun a _ ⟨x, e⟩ => e ▸ (a x).symm⟩
  refine iffSubmoduleMemIInf.2 ⟨h, fun z m => ((Units.mul_inv_eq_iff_eq_mul g).1 (normLePadicAlgCl (fun a p b q => mulIdentity_468 D.mem ((c a).1 p) ((c b).1 q))
    (fun z m o => ?_) (fun z m => (c _).2 fun x => ?_) p3Impl primrecDenumerable (fun i j => ?_)
    (matrixInProof_558 a (norm_nonneg _) Padic.norm_p_lt_one (existsCastSubmatrix p g).mul_inv matrixMatrix_2) z ((c z).2 m))).symm⟩
  · have u := sumGt_5 (Rat.castHom ℝ) ((c z).1 m)
    have := tracePos D.mem.2 (z := z.map (Rat.castHom ℝ)) (by
      rw [mul_neg, neg_mul, ← mul_assoc, mulIdentity_590 u, mul_assoc, mul_assoc,
        ((Commute.one_right _).add_right ((Commute.pow_right (u _) 2).smul_right _)).eq])
      fun e => o (Matrix.ext fun i j => Rat.cast_eq_zero.1 (congrFun₂ e i j))
    rw [← Matrix.map_mul, show ((z * z).map (Rat.castHom ℝ)).trace = ((z * z).trace : ℚ) by simp [trace]] at this
    exact_mod_cast this
  · rw [← one_mulVec x, ← g.mul_inv, ← mulVec_mulVec, h.singleIdentity_3 g.mul_inv]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc z, (c z).1 m, mul_assoc]
  · have := a i j
    change ‖(((p : ℚ)⁻¹ * (g.1 - 1) i j : ℚ) : ℚ_[p])‖ ≤ 1
    rw [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ ((congrArg norm (congrFun₂ (castHomIdentity_4 g.1) i j)).symm.trans_le this) (norm_nonneg _)
theorem connectedComponentInEqIs (h : MvPolynomialIsHomogeneousCondition D.L g.1) {x} (a : x ∈ D.X) (b : aevalIff_2 g.1 x ∈ D.X) : D.Hom D g.1 := ⟨h, fun y c => by
  rw [Dt.X, hermitianDomain, connectedComponentIn_eq b]
  exact (isPreconnected_connectedComponentIn.image (aevalIff_2 g.1) (continuous_const.matrix_mulVec
    continuous_id).continuousOn).subset_connectedComponentIn (F := pts D.L) ⟨x, a, rfl⟩ (Set.image_subset_iff.2 fun z m =>
      (mapMatrixInProof (Rat.castHom ℝ) h).pts (GeneralLinearGroup.map (Rat.castHom ℝ) g).mul_inv (connectedComponentIn_subset _ _ m)) ⟨y, c, rfl⟩⟩
theorem iffAndCongrRightMemConnected : g ∈ Q D ↔ g ∈ G D.L ℚ ∧ D.Hom D g.1 := and_congr_right' ⟨fun h => by
  have o : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  induction h using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => exact ⟨fun x => by simp, fun y a => (congrArg (· ∈ D.X) (aevalIffEqY_2 y)).mpr a⟩
  | mul a b _ _ p q => exact ⟨MvPolynomialIsHomogeneousCondition.mul p.1 q.1, fun y c => (congrArg (· ∈ D.X) (aevalIffIdentity a.1 b.1 y)).mpr (p.2 _ (q.2 y c))⟩
  | inv a _ p => exact connectedComponentInEqIs (MvPolynomialIsHomogeneousCondition.fderivIdentity p.1 a.mul_inv) (p.2 _ o) ((congrArg (· ∈ D.X)
      ((aevalIffIdentity a⁻¹.1 a.1 _).symm.trans (by rw [a.inv_mul, aevalIffEqY_2]))).mpr o), fun h => Subgroup.subset_closure h⟩
theorem aevalIffMembership_2 (h : g ∈ Q D) {x} (a : x ∈ D.X) : aevalIff_2 g.1 x ∈ D.X := (iffAndCongrRightMemConnected.1 h).2.2 x a
theorem subMembershipMvPolynomialMem (h : g ∈ Q D) (l : ℕ) [Fact l.Prime] : existsCastSubmatrix l g ∈ G D.L ℚ_[l] := generalLinearGroupMembership h.1
theorem subMembershipIff (m : 0 < M) (maxLeMaxRightMap : 3 ∣ M) :
    g ∈ (D.subMembership M).map existsIsUnitFactorial ↔ g ∈ Q D ∧ ∀ l : PrImpl, existsCastSubmatrix l g ∈ mvPolynomialInProof_23 D.L (subIffIdeal l) ‖(M : ℚ_[l])‖ := by
  have t := fun A : FlipCondition D.n ℚ => matrixIff_3 (A := A) M (by positivity) (r := fun l => ‖(M : ℚ_[l])‖) fun l => by simp
  have u := fun A : FlipCondition D.n ℚ => matrixIff_3 (A := A) 1 one_ne_zero (r := fun _ => 1) fun l => by simp
  have w : ∀ γ : memPts D.n, expSym M γ.1 1 ↔ ∀ l : PrImpl, matrixInProof_25 (subIffIdeal l) ‖(M : ℚ_[l])‖ ((existsCastSubmatrix l (existsIsUnitFactorial γ)).1 - 1) := fun γ => by
    refine Iff.trans ?_ ((t ((existsIsUnitFactorial γ).1 - 1)).symm.trans (forall_congr' fun l => by rw [← castHomIdentity_4]; rfl))
    have e : ∀ i j, ((existsIsUnitFactorial γ).1 - 1) i j = ((γ.1 - 1) i j : ℤ) := fun i j => by
      simp only [Matrix.sub_apply, one_apply]; push_cast; rfl
    refine ⟨fun h => ?_, fun ⟨B, h⟩ i j => ⟨B i j, ?_⟩⟩
    · choose B h using h
      exact ⟨of B, Matrix.ext fun i j => by simp [e, h]⟩
    · exact_mod_cast (show (M : ℚ) * (B i j : ℚ) = _ from (congrFun₂ h i j).trans (e i j)).symm
  refine ⟨?_, fun ⟨a, b⟩ => ?_⟩
  · rintro ⟨γ, h, rfl⟩
    obtain ⟨a, b⟩ := ((canonicalHeights D M).1 γ).1 h
    have q : existsIsUnitFactorial γ ∈ Q D := iffAndCongrRightMemConnected.2 ⟨aMembership_38 3 le_rfl (idealIdentityIdentity_3 a) (matrixInProof_185 ((w γ).1 b ⟨3, Nat.prime_three⟩) (normBoundInProof_16 maxLeMaxRightMap)), ((canonicalHeights D M).2 γ a).2.2⟩
    exact ⟨q, fun l => pullIffSubring (norm_nonneg _) (logBound_23 M) (subMembershipMvPolynomialMem q l) ((w γ).1 b l) ((u (existsIsUnitFactorial γ⁻¹).1).2 ⟨_, one_smul _ _⟩ l)⟩
  · obtain ⟨A, p⟩ := (u g.1).1 fun l => (submonoidMemUnitsIff (b l)).1
    obtain ⟨B, q⟩ := (u g⁻¹.1).1 fun l => (submonoidMemUnitsIff (b l)).2
    rw [one_smul] at p q
    have e : A * B = 1 := map_injective (Int.cast_injective (α := ℚ)) ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      ((congrArg₂ _ p q).trans (g.mul_inv.trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)))
    obtain ⟨γ, rfl⟩ : ∃ γ, existsIsUnitFactorial γ = g := ⟨⟨A, B, e, mul_eq_one_comm.1 e⟩, Units.ext p⟩
    refine ⟨γ, Subgroup.subset_closure ⟨⟨aevalInProof_4 (Int.castRingHom ℚ) Int.cast_injective (iffAndCongrRightMemConnected.1 a).2.1, Set.Subset.antisymm
      (Set.image_subset_iff.2 fun y c => ?_) fun y c => ⟨_, aevalIffMembership_2 (inv_mem a) c, ?_⟩⟩, (w γ).2 fun l => matrixInProof_831 (b l) (norm_nonneg _)⟩, rfl⟩
    · exact (aevalIffEqArithmeticAction_3 γ y ▸ aevalIffMembership_2 a c :)
    · rw [← aevalIffEqArithmeticAction_3, ← aevalIffIdentity, Units.mul_inv, aevalIffEqY_2]
theorem existsMatrixNormBound (p : ℕ) [Fact p.Prime] (p3Impl : 3 ≤ p) {q : ℕ} {α : FlipCondition D.n ℚ} (h : D.Hom D α) (c : p.Coprime q) (d : p ∣ M)
    (e : SubgroupZModCondition.Eqv q M α 1) : ∃ g ∈ Q D, g.1 = α := by
  have a := matrixInProof_185 (matrixCastHom e c) (normBoundInProof_16 d)
  obtain ⟨g, rfl⟩ : IsUnit α := (isUnit_iff_isUnit_det _).2 <| Ne.isUnit fun o => by
    obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 o
    refine x0 (funext fun i => (Rat.cast_eq_zero (α := ℚ_[p])).1 (norm_le_zero_iff.1 (matrixInProof_558 (X := fun i (_ : Unit) => (x i : ℚ_[p])) (Y := 0) a
      (norm_nonneg _) Padic.norm_p_lt_one (Matrix.ext fun i _ => ?_) (fun _ _ => (subIffIdeal p).ν.map_zero.le) i ())))
    exact ((Rat.castHom ℚ_[p]).map_mulVec α x i).symm.trans (by simp [hx])
  exact ⟨g, iffAndCongrRightMemConnected.2 ⟨aMembership_38 p p3Impl h.1 a, h⟩, rfl⟩
theorem rankOfIsUnitIsUnit : SubsemiringDepAevalIffCondition := fun _ => ⟨fun g h => ⟨fun _ => generalLinearGroupMembership h, iffAndCongrRightMemConnected.trans ⟨fun a => ⟨(rank_of_isUnit _ g.isUnit).trans (Fintype.card_fin _),
  rfl, a.2⟩, fun a => ⟨h, a.2.2⟩⟩, fun ⟨_, a, b⟩ => iffAndCongrRightMemConnected.2 ⟨h, connectedComponentInEqIs (iffSubmoduleMemIInf.1 h).1 a b⟩⟩, fun _ _ m => ⟨detIff m, subMembershipIff m⟩,
  fun _ _ h c => existsMatrixNormBound 3 le_rfl h c.symm dvd_rfl⟩
theorem notBallCountable (h : IsStarProjectionCondition D) : E.SubfieldExplicitInequalities D := fun a p => by
  let U : CoeffConstantZeroCondition D.n := ⟨⟨⟨{a | ∀ y ∈ D.X, ad D.L ℝ y *ᵥ isAdicCompleteIdeal a = 0}, fun p q y c => by rw [addIdentity_26, mulVec_add, p y c, q y c, add_zero]⟩,
    fun y _ => by rw [show isAdicCompleteIdeal 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]⟩, fun c a p y d => by
      rw [show isAdicCompleteIdeal (c • a) = (c : ℝ) • isAdicCompleteIdeal a from funext fun _ => Rat.cast_mul _ _, mulVec_smul, p y d, smul_zero]⟩
  refine (h.2 U fun x a p y c => ?_).elim (fun e => e.le p) fun e => absurd (xEqZero_2 D.mem (mvPolynomialIdentity_4 fun u x => ?_)) h.1
  · have := rangeIdentity_7 (ad D.L ℝ (isAdicCompleteIdeal x)) ((ad D.L ℝ (isAdicCompleteIdeal a)).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip y) fun t => by
      rw [← matrixMapSmulEq]; exact (mulVecDotProductEq _ _).trans (neg_eq_zero.2 (p _ (expMembership _ c)))
    replace this : ad D.L ℝ (ad D.L ℝ (isAdicCompleteIdeal x) *ᵥ y) *ᵥ isAdicCompleteIdeal a = 0 := (mulVecDotProductEq _ _).trans (neg_eq_zero.2 this)
    rwa [mulIdentity_3, sub_mulVec, ← mulVec_mulVec, p y c, mulVec_zero, zero_sub, neg_eq_zero, ← mulVec_mulVec, matrixIdentityMapNegEq_2] at this
  · rw [wMembership (W := ⊥) (U := ⊤) (fun x m => e.ge m _ (mem_connectedComponentIn D.mem)) x yMemSubmodule, zero_mulVec]
abbrev submonoidInProof_2 (D : Dt) (M : ℕ) (l : ℕ) [Fact l.Prime] := mvPolynomialInProof_23 D.L (subIffIdeal l) ‖(M : ℚ_[l])‖
section
variable {N l : ℕ} [Fact l.Prime] {g k : SubsemiringDepSubringCondition D.n l}
theorem submonoidBound_5 (h : M ∣ N) : submonoidInProof_2 D N l ≤ submonoidInProof_2 D M l := mvPolynomialBound_7 (norm_nonneg _) (normBoundInProof_16 h) (logBound_23 M)
theorem mulMemSubmonoid_2 (n : 0 < N) (a : g ∈ G D.L ℚ_[l]) (p : Bd (subIffIdeal l) ‖(N : ℚ_[l])‖⁻¹ g) (h : k ∈ submonoidInProof_2 D (M * N ^ 2) l) :
    g⁻¹ * k * g ∈ submonoidInProof_2 D M l := mulMemMvPolynomial_2 a p (by positivity) h (norm_nonneg _) (by
  have := (valuePos_17 (p := l) n).ne'
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]; apply le_of_eq; field_simp) (logBound_23 M)
end
end PureShimura.AdicIndexBounds.NormNatCastEqOneIffPadicTheory
