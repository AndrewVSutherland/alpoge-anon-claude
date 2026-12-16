import P.SpecialClosureComplexity.AdicRootDecompositions.OnePointReplace2
import P.SpecialClosureComplexity.HilbertFunctionBounds.StarRingAutStar

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.ToValInvZpowTheory
open Matrix Finset ProdFilterNotMulProdFilterMemPrimeTheory IndexIInfLeIndexIInfNeZeroTheory PureShimura.L
open E (snocLast)
open InvariantKernel (matrixInProof_8)
section
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {a y : MatrixMvPolynomialCondition n K} {c : ℕ} {i : ℤ}
theorem addLeN : y ∈ wt L a i ↔ ad L K a *ᵥ y = (i : K) • y := Module.End.mem_eigenspace_iff
theorem iccISupSubtypeEq (z : Zd L c a) {M : Type} [AddCommGroup M] {f g : MatrixMvPolynomialCondition n K →+ M}
    (h : ∀ i : ℤ, |i| ≤ c → ∀ y ∈ wt L a i, f y = g y) (y : MatrixMvPolynomialCondition n K) : f y = g y := by
  have m : y ∈ ⨆ i : Set.Icc (-c : ℤ) c, wt L a i := by rw [iSup_subtype]; exact z.ge trivial
  exact Submodule.iSup_induction _ (motive := fun y => f y = g y) m (fun i => h i (abs_le.2 i.2)) (by simp)
    fun x y p q => by rw [map_add, map_add, p, q]
theorem valuationBound {m : ℕ} {A B : Matrix (Fin m) (Fin n) K} (h : ∀ j, A *ᵥ Pi.single j 1 = B *ᵥ Pi.single j 1) : A = B :=
  ext fun i j => by simpa using congrFun (h j) i
theorem aEqB_13 (z : Zd L c a) {m : ℕ} {A B : Matrix (Fin m) (Fin n) K} (h : ∀ i : ℤ, |i| ≤ c → ∀ y ∈ wt L a i, A *ᵥ y = B *ᵥ y) :
    A = B := valuationBound fun _ => iccISupSubtypeEq z (f := A.mulVecLin.toAddMonoidHom) (g := B.mulVecLin.toAddMonoidHom) h _
theorem mulVecMulVecMulVecSmulMem_4 {A : FlipCondition n K} (h : A * ad L K a = ad L K a * A) (m : y ∈ wt L a i) : A *ᵥ y ∈ wt L a i := addLeN.2 (by
  rw [mulVec_mulVec, ← h, ← mulVec_mulVec, addLeN.1 m, mulVec_smul])
theorem unfoldEndEq (z : Zd L c a) {g A : FlipCondition n K} {f : ℤ → K} (k : ∀ i, ∀ y ∈ wt L a i, g *ᵥ y = f i • y)
    (h : A * ad L K a = ad L K a * A) : A * g = g * A := aEqB_13 z fun i _ y m => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, k i y m, k i _ (mulVecMulVecMulVecSmulMem_4 h m), mulVec_smul]
theorem valueEqZero_120 {e : FlipCondition n K} (h : e ∈ cenImpl L K) (a : MatrixMvPolynomialCondition n K) : ad L K (e *ᵥ a) = e * ad L K a := valuationBound fun j => by
  rw [mulVecDotProductEq, mulVec_mulVec, ← h, ← mulVec_mulVec, mulVecDotProductEq, mulVec_neg, neg_neg, mulVec_mulVec]
variable {T : Submodule K (MatrixMvPolynomialCondition n K)} (R : MemLineSpanInclData L T)
theorem sumIdentity_396 (h : a ∈ T) (y : MatrixMvPolynomialCondition n K) : ad L K a *ᵥ y = ∑ j, R.α j a • R.π j *ᵥ y := by
  have := (R.mulEqDiagonal_2 a h).1 _ (R.dec y).1
  rw [mulVec_sub, sub_eq_zero, mulVec_sum] at this
  refine this.trans (sum_congr rfl fun j _ => ?_)
  obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 j)
  rw [← e, mulVec_smul, ((R.mulEqDiagonal_2 a h).2 j).1, smul_comm]
theorem sumIdentityMulVecSumEq_2 (h : a ∈ T) (m : y ∈ wt L a i) (j : Fin R.m) : R.π j *ᵥ y = 0 ∨ R.α j a = i := by
  have := congrArg (R.π j *ᵥ ·) ((sumIdentity_396 R h y).symm.trans (addLeN.1 m))
  simp only [mulVec_sum, mulVec_smul] at this
  rw [sum_eq_single j (fun k _ d => ?_) (by simp)] at this
  · obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 j)
    rw [show R.π j *ᵥ R.π j *ᵥ y = R.π j *ᵥ y by rw [← e, mulVec_smul, (R.continuousLinearMapProj j).2.1], ← sub_eq_zero, ← sub_smul,
      smul_eq_zero, sub_eq_zero] at this
    exact this.symm
  · obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 k)
    rw [← e, mulVec_smul, (R.continuousLinearMapProj k).2.2.1 j d.symm, smul_zero, smul_zero]
theorem kIdentity_11 (h : a ∈ T) (z : Zd L c a) (j : Fin R.m) : ∃ k : ℤ, |k| ≤ c ∧ R.α j a = k := by_contra fun d => (R.continuousLinearMapProj j).1 (by
  rw [← (R.continuousLinearMapProj j).2.1, aEqB_13 z (B := 0) fun i b y m => ((sumIdentityMulVecSumEq_2 R h m j).resolve_right fun e => d ⟨i, b, e⟩).trans
    (zero_mulVec _).symm, zero_mulVec])
end
section
variable {n : ℕ} {L : LieLattice n} {a : MatrixMvPolynomialCondition n ℂ} {c : ℕ} {u u' : ℂ} {g g' : FlipCondition n ℂ}
theorem coeffEqConstantCoeff_3 (h : LstSubgroupCondition L a u g) (h' : LstSubgroupCondition L a u' g') : LstSubgroupCondition L a (u * u') (g * g') := fun i y m => by
  rw [← mulVec_mulVec, h' i y m, mulVec_smul, h i y m, smul_smul, mul_zpow, mul_comm]
theorem addIdentity_11 (z : Zd L c a) (h : LstSubgroupCondition L a u g) (h' : LstSubgroupCondition L a u g') : g = g' := aEqB_13 z fun i _ y m => (h i y m).trans (h' i y m).symm
theorem addMonoidHomMulLeftInProof (z : Zd L c a) (u0 : u ≠ 0) (h : LstSubgroupCondition L a u g) : MvPolynomialIsHomogeneousCondition L g := fun x =>
  iccISupSubtypeEq z (f := (AddMonoidHom.mulLeft g).comp (matrixInProof_14 L ℂ).toAddMonoidHom)
    (g := (AddMonoidHom.mulRight g).comp (matrixInProof_14 L ℂ ∘ₗ mulVecLin g).toAddMonoidHom) (fun i _ x m => aEqB_13 z fun j _ y m' => by
      change (g * ad L ℂ x) *ᵥ y = (ad L ℂ (g *ᵥ x) * g) *ᵥ y
      rw [← mulVec_mulVec, ← mulVec_mulVec, h (i + j) _ (addLeN.2 (by
        rw [arithmeticEqMvPolynomial, addLeN.1 m, addLeN.1 m', matrixMapSmulEq, smul_mulVec, mulVec_smul, Int.cast_add, add_smul])), h i x m, h j y m', matrixMapSmulEq,
        smul_mulVec, mulVec_smul, smul_smul, zpow_add₀ u0]) x
end
section
variable (v : Val ℂ) {r : ℝ} {u : ℂ}
theorem powBoundInProof_509 (r1 : 1 ≤ r) (a : v.ν u ≤ r) (b : v.ν u⁻¹ ≤ r) {c : ℕ} {k : ℤ} (h : |k| ≤ c) : v.ν (u ^ k - 1) ≤ r ^ c := by
  refine (sub_eq_add_neg _ (1 : ℂ) ▸ v.sumLeMul _ _).trans (max_le ?_ (by simpa using one_le_pow₀ r1))
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, map_pow]
    exact (pow_le_pow_left₀ (v.ν.nonneg _) a _).trans (pow_le_pow_right₀ r1 (by simpa using h))
  · rw [← _root_.inv_zpow', zpow_natCast, map_pow]
    exact (pow_le_pow_left₀ (v.ν.nonneg _) b _).trans (pow_le_pow_right₀ r1 (by simpa using h))
theorem powLeR_6 (r1 : r ≤ 1) (a : v.ν (u - 1) ≤ r) (m : ℕ) : v.ν (u ^ m - 1) ≤ r := by
  induction m with
  | zero => simpa using (v.ν.nonneg _).trans a
  | succ m h =>
    rw [show u ^ (m + 1) - 1 = (u ^ m - 1) * (u - 1) + ((u ^ m - 1) + (u - 1)) by ring]
    exact (v.sumLeMul _ _).trans (max_le ((map_mul _ _ _).trans_le ((mul_le_of_le_one_right (v.ν.nonneg _) (a.trans r1)).trans h))
      ((v.sumLeMul _ _).trans (max_le h a)))
theorem powLeR_3 (r1 : r ≤ 1) (a : v.ν (u - 1) ≤ r) (b : v.ν (u⁻¹ - 1) ≤ r) (k : ℤ) : v.ν (u ^ k - 1) ≤ r := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact zpow_natCast u m ▸ powLeR_6 v r1 a m
  · rw [← _root_.inv_zpow', zpow_natCast]; exact powLeR_6 v r1 b m
variable (pl : MatrixSubalgebraCondition) {q : ℕ} (q0 : 0 < q) (σ : ℂ ≃+* ℂ)
include pl q0
theorem mapIsIntegralIntMapMulLe (h : IsIntegral ℤ (q * u)) : v.ν (σ u) ≤ (v.ν q)⁻¹ := by
  have := (pl 2).2.1 v _ (map_isIntegral_int σ h)
  rw [map_mul, map_natCast, map_mul] at this
  exact (le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 q0.ne'))).2 this |>.trans_eq (mul_one _)
theorem matrixInProof_180 {a b : Type} {A : Matrix a b ℂ} (h : MatrixCastCondition q A) : matrixInProof_25 v (v.ν q)⁻¹ (A.map σ) := fun i j => mapIsIntegralIntMapMulLe v pl q0 σ (h i j)
theorem logBound_2 : 1 ≤ (v.ν q)⁻¹ := by simpa using mapIsIntegralIntMapMulLe v pl q0 (.refl ℂ) (u := 1) (by simpa using isIntegral_natCast q)
end
theorem tor (pl : MatrixSubalgebraCondition) {D : Dt} {x : MatrixMvPolynomialCondition D.n ℝ} {𝔱 : CoeffConstantZeroCondition D.n} {δ : FlipCondition D.n ℚ} {R : MemLineSpanInclData D.L (integralBound 𝔱)} {L : snocLast} {q q₁ c : ℕ}
    (rtImpl : SubmoduleMatrixCondition x δ R L q) (d : q ∣ q₁) (q0 : 0 < q₁) {a : MatrixMvPolynomialCondition D.n ℂ} (h : a ∈ integralBound 𝔱)
    (z : Zd D.L c a) : ∃ g : ℂ → FlipCondition D.n ℂ, ∀ u, u ≠ 0 → LstSubgroupCondition D.L a u (g u) ∧ (∀ s ∈ integralBound 𝔱, g u *ᵥ s = s) ∧
      (∃ k ∈ G D.L ℂ, k.1 = g u ∧ k⁻¹.1 = g u⁻¹) ∧ ((∃ k : _ → ℤ, g u = 1 + ∑ j, (u ^ k j - 1) • R.π j) ∧ ∀ F, subringInProof_7 F →
        (∀ z ∈ L, star z = z → z ∈ F) → u ∈ L ⊔ F → u * star u = 1 → IntegralBoundLieCondition F (g u)) ∧ ∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ) r,
        0 ≤ r → (∀ k : ℤ, |k| ≤ c → v.ν (σ u ^ k - 1) ≤ r) → matrixInProof_25 v (r * (v.ν q₁)⁻¹) ((g u - 1).map σ) := by
  choose k k1Impl k2Impl using kIdentity_11 R h z
  have co : ∀ u, LstSubgroupCondition D.L a u (1 + ∑ j, (u ^ k j - 1) • R.π j) := fun u i y m => by
    have e : ∀ f : ℤ → ℂ, ∑ j, f (k j) • R.π j *ᵥ y = f i • ∑ j, R.π j *ᵥ y := fun f => by
      rw [smul_sum]
      refine sum_congr rfl fun j _ => ?_
      rcases sumIdentityMulVecSumEq_2 R h m j with e | e
      · rw [e, smul_zero, smul_zero]
      · rw [Int.cast_injective ((k2Impl j).symm.trans e)]
    have e' := (addLeN.1 m).symm.trans (sumIdentity_396 R h y)
    simp only [k2Impl, e Int.cast] at e'
    simp only [add_mulVec, one_mulVec, sum_mulVec, smul_mulVec, e fun j => u ^ j - 1]
    rcases eq_or_ne i 0 with rfl | i0
    · simp
    · rw [← smul_right_injective _ (Int.cast_ne_zero.2 i0) e', sub_smul, one_smul, add_sub_cancel]
  refine ⟨_, fun u u0 => ⟨co u, fun s m => by simp [add_mulVec, sum_mulVec, smul_mulVec, fun j => (R.continuousLinearMapProj j).2.2.2 s m], ?_,
    ⟨⟨k, rfl⟩, fun F t r m e i j => TendstoImplicitFunctionOfProdTheory.zMemF_2 rtImpl.pt.2.2 t r ?_ ?_⟩, fun v σ r tendstoGtAtTop b i j => ?_⟩⟩
  · have e := addIdentity_11 z (coeffEqConstantCoeff_3 (co u) (co u⁻¹)) (g' := 1) fun i y _ => by rw [mul_inv_cancel₀ u0, _root_.one_zpow, one_smul, one_mulVec]
    exact ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, ⟨⟨addMonoidHomMulLeftInProof z u0 (co _), addMonoidHomMulLeftInProof z (inv_ne_zero u0) (co _)⟩,
      iffSubmoduleMemBot.2 fun w m => unfoldEndEq z (co u) (m a)⟩, rfl, rfl⟩
  · rw [Matrix.add_apply, Matrix.sum_apply, one_apply]
    exact add_mem (by split_ifs; exacts [one_mem _, zero_mem _]) (sum_mem fun l _ => mul_mem (sub_mem (zpow_mem m _) (one_mem _))
      ((le_sup_left : L ≤ _) ((rtImpl.pr l).2.2.1 i j)))
  · have inv : Function.Involutive R.valuationSubringInProof_2 := fun l => R.inj _ _ fun s m => by rw [((R.mulEqDiagonal_2 s m).2 _).2, ((R.mulEqDiagonal_2 s m).2 _).2, neg_neg]
    rw [Matrix.add_apply, Matrix.sum_apply, star_add, star_sum, ← inv.bijective.sum_comp fun l => ((u ^ k l - 1) • R.π l) i j]
    congr 1
    · rw [one_apply]; split_ifs <;> simp
    refine sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, ← (rtImpl.pr l).2.2.2.2.1, show k (R.valuationSubringInProof_2 l) = -k l from Int.cast_injective (α := ℂ) (by
      rw [Int.cast_neg, ← k2Impl, ← k2Impl, ((R.mulEqDiagonal_2 a h).2 _).2]), star_smul, star_sub, star_one, star_zpow₀,
      eq_inv_of_mul_eq_one_right e, _root_.inv_zpow', map_apply]
  · simp only [add_sub_cancel_left, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_sub,
      map_zpow₀, map_one]
    exact logBound_12 _ (mul_nonneg tendstoGtAtTop (inv_nonneg.2 (v.ν.nonneg _))) fun l _ => (map_mul _ _ _).trans_le
      (mul_le_mul (b _ (k1Impl l)) (matrixInProof_180 v pl q0 σ (xMemZmultiples (rtImpl.pr l).2.1 d) i j) (v.ν.nonneg _) tendstoGtAtTop)
section
variable {D D₁ : Dt} {F : snocLast} {ε : FlipCondition D.n ℂ} {q : ℕ} (b : Bc D D₁ F ε q) {m : Type}
theorem matrixIdentity_80 {a b : Type} (A : Matrix a b ℚ) (σ : ℂ ≃+* ℂ) : (matrixInProof_8 A).map σ = matrixInProof_8 A := ext fun _ _ => map_ratCast σ _
theorem ofRealIdentity_7 {a b c : Type} [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : matrixInProof_8 (A * B) = matrixInProof_8 A * matrixInProof_8 B :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem matrixEqOne_20 {n : ℕ} : matrixInProof_8 (1 : FlipCondition n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem aEqSum_4 (A : Matrix (Fin D₁.n) m ℂ) : A = ∑ σ ∈ b.s, b.J.map σ * (b.J'.map σ * A) := by
  simp only [← Matrix.mul_assoc, ← Matrix.map_mul]
  rw [← Matrix.sum_mul, b.rat.2.2.2.2.2, Matrix.one_mul]
theorem aEqB_22 {A B : Matrix (Fin D₁.n) m ℚ} (h : b.J' * matrixInProof_8 A = b.J' * matrixInProof_8 B) : A = B :=
  Matrix.map_injective (Rat.cast_injective (α := ℂ)) ((aEqSum_4 b (matrixInProof_8 A)).trans ((sum_congr rfl fun σ _ => by
    rw [← matrixIdentity_80 A σ, ← matrixIdentity_80 B σ, ← Matrix.map_mul, h, Matrix.map_mul]).trans (aEqSum_4 b (matrixInProof_8 B)).symm))
theorem matrixIdentity_672 : b.J' * matrixInProof_8 (idealEqTop ℚ b.ι) = ε := by
  have := congrArg (b.J' * ·) b.jjImpl.2.2.2.1
  simp only [← Matrix.mul_assoc, b.jjImpl.1, b.jjImpl.2.2.1] at this
  exact (congrArg _ (ext fun _ _ => Rat.cast_intCast _)).trans this
theorem mulIdentity_411 (e : ε ∈ cenImpl D.L ℂ) (y : MatrixMvPolynomialCondition D₁.n ℂ) : b.J' * ad D₁.L ℂ y = ad D.L ℂ (b.J' *ᵥ y) * b.J' := by
  have := congrArg (b.J' * ·) ((valueEqZero_120 b.jjImpl.2.2.2.2.1 y).symm.trans ((congrArg _ (mulVec_mulVec _ _ _).symm).trans (b.jjImpl.2.2.2.2.2.2 _)))
  simp only [← Matrix.mul_assoc, b.jjImpl.1, b.jjImpl.2.2.1] at this
  rw [this, e, Matrix.mul_assoc, b.jjImpl.2.2.1]
theorem equivPerm {X : GL (Fin D₁.n) ℂ} {Y : GL (Fin D.n) ℂ} {J : Matrix (Fin D.n) (Fin D₁.n) ℂ} (h : J * X.1 = Y.1 * J) :
    J * X⁻¹.1 = Y⁻¹.1 * J := by
  rw [← Matrix.one_mul (J * _), ← Y.inv_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Y.1, ← h, Matrix.mul_assoc, X.mul_inv, Matrix.mul_one]
theorem aevalIdentity_5 (pl : MatrixSubalgebraCondition) {l : PrImpl} (v : valuationSubringInProof l) {r : ℝ} (tendstoGtAtTop : 0 ≤ r) {X : FlipCondition D₁.n ℚ_[l]} (h : ∀ σ : ℂ ≃+* ℂ, ∃ Y : FlipCondition D.n ℂ,
    b.J'.map σ * X.map v.κ = Y * b.J'.map σ ∧ matrixInProof_25 v.toVal r (Y - 1)) : matrixInProof_25 (subIffIdeal l) (max ((v.ν q)⁻¹ * (r * (v.ν q)⁻¹)) 1) X := by
  have p := inv_nonneg.2 (v.ν.nonneg q)
  have : matrixInProof_25 v.toVal ((v.ν q)⁻¹ * (r * (v.ν q)⁻¹)) (X.map v.κ - 1) := fun i j => by
    rw [aEqSum_4 b (_ - 1), Matrix.sum_apply]
    refine logBound_12 _ (by positivity) fun σ _ => (matrixInProof_180 _ pl b.toAffinePoint.2.1 σ b.rat.2.2.1).mul ?_ p (by positivity) i j
    obtain ⟨Y, e, k⟩ := h σ
    simpa only [Matrix.mul_sub, Matrix.sub_mul, e, Matrix.mul_one, Matrix.one_mul] using
      k.mul (matrixInProof_180 _ pl b.toAffinePoint.2.1 σ b.rat.2.2.2.1) tendstoGtAtTop p
  exact fun i j => (v.nm _).ge.trans (by
    simpa using (matrixInProof_185 this (le_max_left _ _)).add (matrixInProof_185 matrixMatrix_2 (le_max_right _ _)) i j)
end
end PureShimura.AdicIndexBounds.ToValInvZpowTheory
