import P.PureShimuraVarieties.SymplecticEmbeddings.IsPrincipal
import P.PureShimuraVarieties.SymplecticEmbeddings.TopologicalClosureCosSqArctan

set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.idealMvPolynomial_6
open Matrix Complex PureShimura.L PureShimura.SymplecticEmbeddings Polynomial Submodule
open Lie (colIdentity)
open scoped ComplexOrder
variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} {T U V A B : CoeffConstantZeroCondition D.n} {v : MatrixMvPolynomialCondition D.n ℚ}

theorem mulVecDotProductEq_3 (u v : MatrixMvPolynomialCondition D.n ℚ) : isAdicCompleteIdeal u ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ isAdicCompleteIdeal v = ((u ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ v : ℚ) : ℝ) := by
  simp [isAdicCompleteIdeal, isKillingDistinct, dotProduct, mulVec]
theorem valueEqZero_1378 {u : MatrixMvPolynomialCondition D.n ℝ} (o : ∀ v ∈ V, u ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ isAdicCompleteIdeal v = 0) : ∀ w ∈ submoduleInProof_2 V, u ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ w = 0 :=
  (submoduleIff (W := LinearMap.ker (dotProductBilin ℝ ℝ u ∘ₗ (isKillingDistinct D.L ℝ).mulVecLin))).2 o
theorem mulEqZero (h : D.SubSubmoduleCondition V y) {u : MatrixMvPolynomialCondition D.n ℝ} (m : u ∈ submoduleInProof_2 V) (o : ∀ v ∈ V, u ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ isAdicCompleteIdeal v = 0) : u = 0 :=
  by_contra fun n => (matrixNeg h.1 n).ne (valueEqZero_1378 o _ (matrixMemSubmodule_2 h u m))
theorem yEqZero_12 (h : D.SubSubmoduleCondition V y) (m : v ∈ V) (o : ∀ w ∈ V, v ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ w = 0) : v = 0 :=
  funext fun i => (Rat.cast_eq_zero (α := ℝ)).1 (congrFun (mulEqZero h (submoduleMembership m) fun w b => by rw [mulVecDotProductEq_3, o w b, Rat.cast_zero]) i)
theorem supportIdentity (l : A ≤ V) (h : ∀ v ∈ V, (∀ a ∈ A, v ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ a = 0) → v = 0) : A = V :=
  eq_of_le_of_finrank_le l ((LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.domRestrict₁₂ (Matrix.toBilin' (isKillingDistinct D.L ℚ)) V A) ((injective_iff_map_eq_zero _).2 fun v e =>
      Subtype.ext (h v v.2 fun a m => (Matrix.toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨a, m⟩)))).trans
    Subspace.dual_finrank_eq.le)
theorem adjoinLeSubmodule (l : A ≤ V) (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, ∀ v ∈ V, ad D.L ℚ (φ ∘ y) *ᵥ v ∈ A) :
    ∀ x ∈ D.subDep y, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ A := by
  obtain ⟨N, n⟩ : ∃ N : CoeffConstantZeroCondition D.n, ∀ x, x ∈ N ↔ ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ A :=
    ⟨⨅ v ∈ V, A.comap (ad D.L ℚ v).mulVecLin, fun x => by
      simp only [mem_iInf, mem_comap, mulVecLin_apply, mulVecDotProductEq x, neg_mem_iff]⟩
  refine fun x m => (n x).1 (sInf_le (s := {U | D.Sub U ∧ y ∈ submoduleInProof_2 U}) (a := N)
    ⟨fun a p b q => (n _).2 fun v c => ?_, toRMemSubmodule.2 fun φ => (n _).2 (h φ)⟩ m)
  rw [mulIdentity_3, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_mem ((n a).1 p _ (l ((n b).1 q v c))) ((n b).1 q _ (l ((n a).1 p v c)))
theorem aevalEqU (h : ad D.L ℝ y *ᵥ isAdicCompleteIdeal v = 0) : v ∈ D.cenImpl (D.subDep y) := cenIff.2 fun x m =>
  adjoinLeSubmodule (A := ⊥) (V := ⨅ φ : ℝ →ₗ[ℚ] ℚ, LinearMap.ker (ad D.L ℚ (φ ∘ y)).mulVecLin) bot_le
    (fun φ _ c => (mem_iInf _).1 c φ) x m v
    ((mem_iInf _).2 fun φ => (matrixIdentityMapNegEq φ y v).symm.trans (by rw [h]; exact funext fun _ => map_zero φ))
theorem colLeSpan (h : D.SubSubmoduleCondition V y) : ∀ x ∈ D.subDep y, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V :=
  adjoinLeSubmodule le_rfl fun φ v c => matrixIdentityMapNegEq φ y v ▸ toRMemSubmodule.1 (h.2.2 v c) φ
theorem subDep_12 (h : D.SubSubmoduleCondition V y) : ∀ x ∈ D.subDep y, ∀ v ∈ V, ad D.L ℚ v *ᵥ x ∈ V := fun x a v c => by
  rw [mulVecDotProductEq]; exact neg_mem (colLeSpan h x a v c)
theorem inlEqMvPolynomial (hy : y ∈ D.X) (l : V ≤ D.subDep y) (h : ∀ x ∈ D.subDep y, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V) : D.SubSubmoduleCondition V y :=
  ⟨hy, fun x a => h x (l a), fun v c => toRMemSubmodule.2 fun φ => by
    rw [matrixIdentityMapNegEq]; exact h _ (toRMemSubmodule.1 (subDep_2 hy).2.2 φ) v c⟩
theorem submoduleMembership_44 {x : MatrixMvPolynomialCondition D.n ℚ} (a : x ∈ V) (b : v ∈ V) : ad D.L ℚ x *ᵥ v ∈ D.aevalEqPolynomial V := subset_span ⟨x, a, v, b, rfl⟩
theorem aBound_25 (s : ∀ x ∈ V, ∀ z ∈ V, ad D.L ℚ x *ᵥ z ∈ A) : D.aevalEqPolynomial V ≤ A :=
  span_le.2 (by rintro _ ⟨x, a, z, b, rfl⟩; exact s x a z b)
theorem zilberPinkConjectureEqToL (hy : y ∈ D.X) : D.aevalEqPolynomial (D.subDep y) ≤ D.subDep y := aBound_25 (subDep_2 hy).2.1
theorem subDep_10 (hy : y ∈ D.X) : D.SubSubmoduleCondition (D.aevalEqPolynomial (D.subDep y)) y := inlEqMvPolynomial hy (zilberPinkConjectureEqToL hy) fun _ a _ c => submoduleMembership_44 a (zilberPinkConjectureEqToL hy c)
theorem vEqZero_18 (hy : y ∈ D.X) (a : v ∈ D.aevalEqPolynomial (D.subDep y)) (c : v ∈ D.cenImpl (D.subDep y)) : v = 0 :=
  yEqZero_12 (subDep_10 hy) a (aBound_25 (A := LinearMap.ker (dotProductBilin ℚ ℚ v ∘ₗ (isKillingDistinct D.L ℚ).mulVecLin)) fun x m z _ => by
    change v ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ ad D.L ℚ x *ᵥ z = 0
    rw [← neg_eq_zero, ← vecMulTransposeDotProductMulVecEq, cenIff.1 c x m, zero_dotProduct])
theorem cenInProof_2 (t : D.SubSubmoduleCondition T y) (l : T ≤ D.subDep y) (h : D.SubSubmoduleCondition V y) : D.SubSubmoduleCondition (T ⊓ D.cenImpl V) y :=
  inlEqMvPolynomial h.1 (inf_le_left.trans l) fun x a v c => ⟨colLeSpan t x a v c.1, cenIff.2 fun u b => by
    rw [arithmeticEqMvPolynomial, cenIff.1 c.2 u b, cenIff.1 c.2 _ (subDep_12 h x a u b), mulVec_zero, add_zero]⟩
theorem split (t : D.SubSubmoduleCondition T y) (l : T ≤ D.subDep y) (h : D.SubSubmoduleCondition V y) (w : D.aevalEqPolynomial V ≤ A) (w' : A ≤ T) : T ⊓ D.cenImpl V ⊔ A = T :=
  supportIdentity (sup_le inf_le_left w') fun v m o => yEqZero_12 (cenInProof_2 t l h) ⟨m, cenIff.2 fun u a => yEqZero_12 h (subDep_12 h v (l m) u a) fun z b => by
    rw [vecMulTransposeDotProductMulVecEq, o _ (mem_sup_right (w (submoduleMembership_44 a b))), neg_zero]⟩ fun w c => o w (mem_sup_left c)
theorem polynomialIdentity (hy : y ∈ D.X) : zzImpl y ⊔ D.aevalEqPolynomial (D.subDep y) = D.subDep y :=
  split (submoduleSpanInduction (subDep_2 hy)) le_rfl (submoduleSpanInduction (subDep_2 hy)) le_rfl (zilberPinkConjectureEqToL hy)
theorem valuationPrimesMulVecLin (h : D.SubSubmoduleCondition V y) (l : V ≤ D.aevalEqPolynomial (D.subDep y)) : D.valuationPrimes V y :=
  ⟨h, fun U' _ p => inf_eq_left.1 (supportIdentity inf_le_left fun v m o => vEqZero_18 h.1 (l m) (aevalEqU (mulEqZero h (h.2.2 v m) fun w b => by
    rw [vecMulTransposeDotProductMulVecEq, valueEqZero_1378 (V := V ⊓ U') (fun z c => by rw [mulVecDotProductEq_3, o z c, Rat.cast_zero]) _
      (submoduleIdentity_4.ge ⟨h.2.2 w b, p ⟨h.2.2 w b, _, rfl⟩⟩), neg_zero])))⟩
theorem finSuccEquivGtScalarColumnImage (h : D.SubSubmoduleCondition V y) (l : V ≤ D.aevalEqPolynomial (D.subDep y)) (a : v ∈ V) (c : v ∈ D.cenImpl V) : v = 0 :=
  vEqZero_18 h.1 (l a) (cenIff.2 fun x m => yEqZero_12 h (colLeSpan h x m v a) fun u b => by
    rw [mulVecDotProductEq, neg_dotProduct, vecMulTransposeDotProductMulVecEq, mulVecDotProductEq v, cenIff.1 c u b]; simp)

theorem singleIdentity_8 {M : Type} [AddCommGroup M] [Module ℂ M] (Φ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] M)
    (h : ∀ x ∈ A, ∀ z ∈ B, Φ (comapIdentity (isAdicCompleteIdeal x)) (comapIdentity (isAdicCompleteIdeal z)) = 0) : ∀ x ∈ integralBound A, ∀ z ∈ integralBound B, Φ x z = 0 := fun _ a z b =>
  integralBoundLeLinearMap (W := LinearMap.ker (Φ.flip z)) (fun x a => integralBoundLeLinearMap (W := LinearMap.ker (Φ _)) (h x a) b) a
theorem comapIdentityIdentity_33 (x z : MatrixMvPolynomialCondition D.n ℚ) : ad D.L ℂ (comapIdentity (isAdicCompleteIdeal x)) *ᵥ comapIdentity (isAdicCompleteIdeal z) = comapIdentity (isAdicCompleteIdeal (ad D.L ℚ x *ᵥ z)) := by
  rw [← matrixIdentityMapNegEq_2, comapIdentityIdentity_8]; rfl
theorem coeffEqF {n : ℕ} : comapIdentity (isAdicCompleteIdeal (0 : MatrixMvPolynomialCondition n ℚ)) = 0 := funext fun _ => by simp [comapIdentity, isAdicCompleteIdeal]
theorem mvPolynomialNeAeval (h : B ≤ D.cenImpl A) : ∀ x ∈ integralBound A, ∀ z ∈ integralBound B, ad D.L ℂ x *ᵥ z = 0 :=
  singleIdentity_8 (toLin'.toLinearMap ∘ₗ matrixInProof_14 D.L ℂ) fun x a z b => (comapIdentityIdentity_33 x z).trans (by rw [cenIff.1 (h b) x a, coeffEqF])
theorem totalDegreeEqAeval (W : subringInProof_5 D.n ℂ) : ∃ U : CoeffConstantZeroCondition D.n, ∀ x, x ∈ U ↔ comapIdentity (isAdicCompleteIdeal x) ∈ W :=
  ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), fun x => by rw [comapIdentityEqCastHom]; rfl⟩
theorem comapIffValuation_2 (m : v ∈ U) : comapIdentity (isAdicCompleteIdeal v) ∈ integralBound U := comapIdentityMemIntegralBound.2 (submoduleMembership m)
theorem powLeMul_8 {x : MatrixMvPolynomialCondition D.n ℂ} (h : ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ x = 0) : x = 0 :=
  integralBoundLeLinearMap (U := ⊥) (W := ⊥) (fun x a => by rw [(mem_bot ℚ).1 a, coeffEqF]; rfl) (toCMemIntegralBound.2 h)

theorem wIdentity_2 {ι : Type} [Fintype ι] [DecidableEq ι] {H X : Matrix ι ι ℂ} (p : H.PosDef) (e : Xᴴ * H = H * X) {c : ℕ}
    (h : ∀ (t : ℂ) v, v ≠ 0 → X *ᵥ v = t • v → ‖t‖ ≤ c ∧ ∃ k : ℤ, t = k) : Zd c X := by
  unfold Zd
  generalize hq : (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - C i : ℤ[X])) = q
  have k := aevalEqZero_19 (X := X) (p := q.map (algebraMap ℤ ℂ)) fun t v n a => by
    obtain ⟨k1Impl, k, rfl⟩ := h t v n a
    rw [← hq, Polynomial.map_prod, eval_prod]
    rw [Complex.norm_intCast] at k1Impl
    exact Finset.prod_eq_zero (i := k) (Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast k1Impl))) (by simp)
  rw [map_pow, aeval_map_algebraMap] at k
  have e' : (aeval X q)ᴴ * H = H * aeval X q := by
    clear hq k
    induction q using Polynomial.induction_on with
    | C a => rw [aeval_C, eq_intCast, conjTranspose_intCast, Int.cast_comm]
    | add p q a b => rw [map_add, conjTranspose_add, add_mul, mul_add, a, b]
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc]
      generalize C a * Polynomial.X ^ n = r at h
      conv_rhs => rw [mul_comm r]
      rw [map_mul, map_mul, aeval_X, conjTranspose_mul, mul_assoc, h, ← mul_assoc, e, mul_assoc]
  generalize aeval X q = N at k e'
  have z : ∀ j u, N ^ j *ᵥ N *ᵥ u = 0 → N *ᵥ u = 0 := fun j => by
    induction j with
    | zero => simp
    | succ j ih => exact fun u h => by_contra fun n => (p.dotProduct_mulVec_pos n).ne' (by
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, e', ← mulVec_mulVec,
          ih _ (by rwa [pow_succ, ← mulVec_mulVec] at h)]; simp)
  exact toLin'.map_eq_zero_iff.1 (LinearMap.ext fun u => z _ u (by rw [k, zero_mulVec]))
theorem factorialComapIdentity (hy : y ∈ D.X) {a b : MatrixMvPolynomialCondition D.n ℝ} (measureInProof_2 : a ∈ submoduleInProof_2 (zzImpl y)) (submoduleInProof_8 : b ∈ submoduleInProof_2 (D.aevalEqPolynomial (D.subDep y))) (e : a + b = y) :
    Zd (D.n.factorial * (1 + D.n ^ 2)) (ad D.L ℂ ((D.n.factorial : ℂ) • I • comapIdentity a)) := by
  have algebraMapAddApply := (subDep_2 hy).2.2
  refine wIdentity_2 (H := matrixInProof_178 (D.summableGtExp y)) (matrixPosDef_6 (bijSubMembershipMem hy).2) ?_ fun t v n h => ?_
  · have := mulEqMatrix_3 hy a
    rw [matrixEqAdd_8, submoduleIff_4.1 (submoduleIff_2.2 inf_le_right measureInProof_2) y algebraMapAddApply, mulVec_zero, smul_zero, add_zero] at this
    have := congrArg matrixInProof_178 this
    rw [map_mul, map_neg, map_mul, ← matrixIdentity_264, show matrixInProof_178 (ad D.L ℝ a) = ad D.L ℂ (comapIdentity a) from (comapIdentityEqOfRealHom a).symm] at this
    generalize matrixInProof_178 (D.summableGtExp y) = H at this
    simp [matrixMapSmulEq, this]
  have c : ∀ x ∈ integralBound (D.subDep y), ad D.L ℂ x *ᵥ (I • comapIdentity a) = 0 := fun x m =>
    mvPolynomialNeAeval (B := zzImpl y) inf_le_right x m _ (smul_mem _ _ (comapIdentityMemIntegralBound.2 measureInProof_2))
  have m : I • comapIdentity y ∈ integralBound (D.subDep y) := smul_mem _ _ (comapIdentityMemIntegralBound.2 algebraMapAddApply)
  have hRLeY : ∀ x, ad D.L ℂ (I • comapIdentity y) *ᵥ ad D.L ℂ (I • comapIdentity y) *ᵥ ad D.L ℂ (I • comapIdentity y) *ᵥ x = ad D.L ℂ (I • comapIdentity y) *ᵥ x := fun x => by
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', matrixMapSmulEq, _root_.smul_pow, comapIdentityIdentity (bijSubMembershipMem hy), I_pow_three, neg_smul_neg]
  have e' : I • comapIdentity b = I • comapIdentity y - I • comapIdentity a := by rw [← e]; ext i; simp [comapIdentity, mul_add]
  have st : ∀ x ∈ integralBound (D.subDep y), ad D.L ℂ (I • comapIdentity y) *ᵥ x ∈ integralBound (D.subDep y) := lieSub_4 (subDep_2 hy).2.1 _ m
  have k : ∀ x ∈ integralBound (D.subDep y), ad D.L ℂ (I • comapIdentity b) * ad D.L ℂ x - ad D.L ℂ x * ad D.L ℂ (I • comapIdentity b) =
      ad D.L ℂ (ad D.L ℂ (I • comapIdentity y) *ᵥ x) := fun x m => by
    rw [← mulIdentity_3, e', subIdentity, sub_mulVec, mulVecDotProductEq (I • comapIdentity a), c x m, neg_zero, sub_zero]
  obtain ⟨Q, q⟩ := totalDegreeEqAeval ((span ℂ {Z | ∃ Y ∈ ad D.L ℂ '' integralBound (D.subDep y), ∃ Y' ∈ ad D.L ℂ '' integralBound (D.subDep y),
    Y * Y' - Y' * Y = Z}).comap (matrixInProof_14 D.L ℂ))
  have g := fun (l : ℂ) w => cardEqK_3 (X := ad D.L ℂ (I • comapIdentity b)) (integralBoundLeLinearMap (fun x a => (q x).1 (aBound_25 (fun x a z b => (q _).2
    (subset_span ⟨_, ⟨_, comapIffValuation_2 a, rfl⟩, _, ⟨_, comapIffValuation_2 b, rfl⟩, by rw [← mulIdentity_3, comapIdentityIdentity_33]; rfl⟩)) a)) (smul_mem _ I (comapIdentityMemIntegralBound.2 submoduleInProof_8)))
    (by
      rintro _ ⟨x, m, rfl⟩ _ _ rfl rfl
      rw [k x m, k _ (st x m), k _ (st _ (st x m)), hRLeY]) (l := l) (v := w)
  have subIffAsIdeal := mulIdentity_3 (L := D.L) (I • comapIdentity y) (I • comapIdentity a)
  rw [c _ m, valueEqZero, eq_comm, sub_eq_zero] at subIffAsIdeal
  rw [e', subIdentity, Fintype.card_fin] at g
  rw [matrixMapSmulEq, smul_mulVec] at h
  have pairIdentity : (D.n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 D.n.factorial_ne_zero
  obtain ⟨l, rfl⟩ : ∃ l, t = D.n.factorial * l := ⟨_, (mul_div_cancel₀ t pairIdentity).symm⟩
  rw [mul_smul] at h
  replace h := smul_right_injective _ pairIdentity h
  generalize ad D.L ℂ (I • comapIdentity y) = Y at g subIffAsIdeal hRLeY
  generalize ad D.L ℂ (I • comapIdentity a) = A at g subIffAsIdeal h
  have u : ∀ w, A *ᵥ w = l • w → A *ᵥ Y *ᵥ w = l • Y *ᵥ w := fun w h => by
    rw [mulVec_mulVec, ← subIffAsIdeal, ← mulVec_mulVec, h, mulVec_smul]
  obtain ⟨s, s1, w, finsuppStrictBound, w1Impl, w2Impl⟩ : ∃ s : ℤ, ‖(s : ℂ)‖ ≤ 1 ∧ ∃ w ≠ 0, Y *ᵥ w = (s : ℂ) • w ∧ A *ᵥ w = l • w := by
    by_cases h1 : Y *ᵥ v = 0
    · exact ⟨0, by simp, v, n, by simpa, h⟩
    by_cases h2 : Y *ᵥ Y *ᵥ v = Y *ᵥ v
    · exact ⟨1, by simp, _, h1, by rw [h2, Int.cast_one, one_smul], u _ h⟩
    exact ⟨-1, by simp, _, sub_ne_zero.2 h2, by rw [mulVec_sub, hRLeY, Int.cast_neg, Int.cast_one, neg_one_smul, neg_sub],
      by rw [mulVec_sub, u _ h, u _ (u _ h), smul_sub]⟩
  obtain ⟨g1, j, g2⟩ := g (s - l) w finsuppStrictBound (by rw [sub_mulVec, w1Impl, w2Impl, sub_smul])
  refine ⟨?_, D.n.factorial * s - j, by push_cast; linear_combination -g2⟩
  rw [norm_mul, Complex.norm_natCast]; push_cast
  exact mul_le_mul_of_nonneg_left ((norm_le_norm_add_norm_sub _ _).trans (add_le_add s1 g1)) (Nat.cast_nonneg _)
theorem cardIdentityEqZero (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (D : Dt) : ∃ c : ℕ, ∀ y ∈ D.X, integralBound (zzImpl y) ≤ span ℂ {z ∈ integralBound (zzImpl y) | Zd c (ad D.L ℂ z)} := by
  refine ⟨D.n.factorial * (1 + D.n ^ 2), fun y hy => ?_⟩
  obtain ⟨a, measureInProof_2, b, submoduleInProof_8, e⟩ := mem_sup.1 (submoduleIdentity_9.le (submoduleIff_2.2 (polynomialIdentity hy).ge (subDep_2 hy).2.2))
  have k := factorialComapIdentity hy measureInProof_2 submoduleInProof_8 e
  generalize D.n.factorial * (1 + D.n ^ 2) = c at k
  obtain ⟨Q, q⟩ := totalDegreeEqAeval (span ℂ {z ∈ integralBound (zzImpl y) | Zd c (ad D.L ℂ z)})
  have l : Q ≤ zzImpl y := fun x m => submoduleIff_8.1 (comapIdentityMemIntegralBound.1 (span_le.2 (fun _ => And.left) ((q x).1 m)))
  have d : _ ≤ integralBound Q := algebraMapIdentity_4 (fun _ => PureShimura.GaloisActionOnPoints.CosAddSinAddTheory.aIdentity_6 a2) (W := span ℂ {z ∈ integralBound (zzImpl y) | Zd c (ad D.L ℂ z)}) (fun τ w m => by
    induction m using span_induction with
    | mem z m =>
      refine subset_span ⟨integralBoundMembership_5 τ m.1, ?_⟩
      rw [show ad D.L ℂ (τ ∘ z) = τ.toRingHom.mapMatrix.toIntAlgHom (ad D.L ℂ z) by ext; simp [ad, Matrix.sum_apply], Zd,
        aeval_algHom_apply, m.2, map_zero]
    | zero => rw [show τ ∘ (0 : MatrixMvPolynomialCondition D.n ℂ) = 0 from funext fun _ => map_zero τ]; exact zero_mem _
    | add x z _ _ p r => rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _]; exact add_mem p r
    | smul s x _ p => rw [show τ ∘ (s • x) = τ s • τ ∘ x from funext fun _ => map_mul τ _ _]; exact smul_mem _ _ p)
    fun x m => by rw [← comapIdentityEqCastHom] at m ⊢; exact comapIffValuation_2 ((q x).2 m)
  have l' : Q ⊔ D.aevalEqPolynomial (D.subDep y) ≤ D.subDep y := sup_le (l.trans inf_le_left) (zilberPinkConjectureEqToL hy)
  have s : D.subDep y ≤ Q ⊔ D.aevalEqPolynomial (D.subDep y) := sInf_le ⟨fun _ a _ b => mem_sup_right (submoduleMembership_44 (l' a) (l' b)),
    submoduleIdentity_9.ge (mem_sup.2 ⟨a, comapIdentityMemIntegralBound.1 ((smul_mem_iff _ I_ne_zero).1 ((smul_mem_iff _ (Nat.cast_ne_zero.2 D.n.factorial_ne_zero)).1
      (d (subset_span ⟨smul_mem _ _ (smul_mem _ _ (comapIdentityMemIntegralBound.2 measureInProof_2)), k⟩)))), b, submoduleInProof_8, e⟩)⟩
  refine integralBoundLeLinearMap fun z m => (q z).1 ?_
  obtain ⟨u, u1, w, w1Impl, rfl⟩ := mem_sup.1 (s m.1)
  rwa [vEqZero_18 hy w1Impl ((Submodule.add_mem_iff_right _ (l u1)).1 m).2, add_zero]

theorem mulIdentity_985 {g : ℕ} {τ : SiegelModularVarieties.Pt g} (h : τ ∈ SiegelModularVarieties.pNeEval g) : SiegelModularVarieties.ofRealIdentity τ * SiegelModularVarieties.ofRealIdentity τ = -1 := by
  have u := (isUnit_iff_isUnit_det _).1 h.2.isUnit
  have a := mul_nonsing_inv _ u
  have b := nonsing_inv_mul _ u
  unfold SiegelModularVarieties.ofRealIdentity
  generalize (τ.map im)⁻¹ = R at a b
  generalize τ.map im = Q at a b
  generalize τ.map re = P
  have c : Q * (R * P) = P := by rw [← mul_assoc, a, one_mul]
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj]
  simp only [mul_neg, neg_mul, mul_add, add_mul, mul_assoc, a, b, c, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> abel
section
variable {E : Type} [Ring E] [Algebra ℂ E] {σ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] E}
variable (y U σ) in
def submoduleAddSubmonoid : Prop := ∀ x ∈ integralBound U, (∀ x' ∈ integralBound U, σ (colIdentity D.L ℂ x x') = σ x * σ x' - σ x' * σ x) ∧
  (D.natDegreeNeEval_2 y *ᵥ x = x ∨ D.pm y *ᵥ x = x → ∀ τ : ℂ ≃+* ℂ, σ (τ ∘ x) ^ 2 = 0)
theorem submoduleAddSubmonoid.algebraMapLeMul [FiniteDimensional ℂ E] (s : submoduleAddSubmonoid y U σ) (i : ∀ x ∈ integralBound U, σ x = 0 → x = 0) :
    ∃ (m : ℕ) (σ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] FlipCondition m ℂ), subMembershipSubalgebra y U σ ∧ Set.InjOn σ (integralBound U) :=
  ⟨_, (Algebra.leftMulMatrix (Module.finBasis ℂ E)).toLinearMap ∘ₗ σ, fun x a =>
    ⟨fun z b => by simp [(s x a).1 z b], fun p τ => (map_pow (Algebra.leftMulMatrix (Module.finBasis ℂ E)) _ _).symm.trans
      (by rw [(s x a).2 p τ, map_zero])⟩,
    fun x a z b e => sub_eq_zero.1 (i _ (sub_mem a b) ((map_sub σ x z).trans
      (sub_eq_zero.2 (Algebra.leftMulMatrix_injective (Module.finBasis ℂ E) e))))⟩
theorem integralBoundIdentity_2 : integralBound (A ⊔ B) ≤ integralBound A ⊔ integralBound B := by
  obtain ⟨Q, q⟩ := totalDegreeEqAeval (integralBound A ⊔ integralBound B)
  exact integralBoundLeLinearMap fun x a => (q x).1 (sup_le (c := Q) (fun x a => (q x).2 (mem_sup_left (comapIffValuation_2 a)))
    (fun x a => (q x).2 (mem_sup_right (comapIffValuation_2 a))) a)
theorem andSelfMemNhdsWithin (h : D.SubSubmoduleCondition A y) {x : MatrixMvPolynomialCondition D.n ℂ} (a : x ∈ integralBound A) : D.natDegreeNeEval_2 y *ᵥ x ∈ integralBound A ∧ D.pm y *ᵥ x ∈ integralBound A := by
  have k : ∀ x ∈ integralBound A, D.ofRealIdentity_2 y *ᵥ x ∈ integralBound A := integralBoundLeLinearMap (W := (integralBound A).comap (D.ofRealIdentity_2 y).mulVecLin) fun x a =>
    (congrArg (· ∈ integralBound A) (comapIdentityIdentity_8 y (isAdicCompleteIdeal x))).mp (comapIdentityMemIntegralBound.2 (h.2.2 x a))
  simp only [Dt.natDegreeNeEval_2, Dt.pm, neg_mulVec, smul_mulVec, add_mulVec, sub_mulVec, pow_two, ← mulVec_mulVec]
  exact ⟨neg_mem (smul_mem _ _ (add_mem (smul_mem _ _ (k x a)) (k _ (k x a)))),
    smul_mem _ _ (sub_mem (smul_mem _ _ (k x a)) (k _ (k x a)))⟩
theorem submoduleAddSubmonoid.ext (s : submoduleAddSubmonoid y A σ) (h : D.SubSubmoduleCondition A y) (h' : D.SubSubmoduleCondition B y) (c : B ≤ D.cenImpl A) {π : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition D.n ℂ}
    (p : ∀ a ∈ integralBound A, ∀ b ∈ integralBound B, π (a + b) = a) : submoduleAddSubmonoid y (A ⊔ B) (σ ∘ₗ π) := fun x m => by
  obtain ⟨a, measureInProof_2, b, submoduleInProof_8, rfl⟩ := mem_sup.1 (integralBoundIdentity_2 m)
  refine ⟨fun z m => ?_, fun e τ => ?_⟩
  · obtain ⟨a', ma', b', mb', rfl⟩ := mem_sup.1 (integralBoundIdentity_2 m)
    simp only [LinearMap.comp_apply]
    rw [p a measureInProof_2 b submoduleInProof_8, p a' ma' b' mb', ← (s a measureInProof_2).1 a' ma', ← p _ (lieSub_4 h.2.1 a measureInProof_2 a' ma') _ (lieSub_4 h'.2.1 b submoduleInProof_8 b' mb')]
    simp only [colIdentity, addIdentity_2, add_mulVec, mulVec_add, mvPolynomialNeAeval c a measureInProof_2 b' mb', mulVecDotProductEq b a', mvPolynomialNeAeval c a' ma' b submoduleInProof_8, neg_zero, add_zero,
      zero_add]
  rw [LinearMap.comp_apply, show τ ∘ (a + b) = τ ∘ a + τ ∘ b from funext fun _ => map_add τ _ _,
    p _ (integralBoundMembership_5 τ measureInProof_2) _ (integralBoundMembership_5 τ submoduleInProof_8)]
  exact (s a measureInProof_2).2 (e.imp (fun e => by rw [← p _ (andSelfMemNhdsWithin h measureInProof_2).1 _ (andSelfMemNhdsWithin h' submoduleInProof_8).1, ← mulVec_add, e, p a measureInProof_2 b submoduleInProof_8])
    fun e => by rw [← p _ (andSelfMemNhdsWithin h measureInProof_2).2 _ (andSelfMemNhdsWithin h' submoduleInProof_8).2, ← mulVec_add, e, p a measureInProof_2 b submoduleInProof_8]) τ
theorem sq0Impl {J X : E} {s : ℂ} (j : J * J = -1) (s0 : s ≠ 0) (h : J * X - X * J = s • X) : X ^ 2 = 0 := by
  have a : J * X = -(X * J) := smul_right_injective _ s0 (by
    change s • _ = s • _
    rw [smul_neg, ← mul_smul_comm, ← smul_mul_assoc, ← h, mul_sub, sub_mul, ← mul_assoc, mul_assoc X, j]; noncomm_ring)
  refine (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero s0)).1 ?_
  have b : J * X * X = X * X * J := by rw [a, neg_mul, mul_assoc, a, mul_neg, neg_neg, mul_assoc]
  rw [mul_smul, two_smul, pow_two]
  nth_rewrite 1 [← smul_mul_assoc]
  rw [← mul_smul_comm, ← h, sub_mul, b]; noncomm_ring
end
theorem isNonarchimedeanIff {g : ℕ} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] SiegelModularVarieties.matrixSymplecticGroup g ℚ} {τ : SiegelModularVarieties.Pt g} (h : Real D U ρ y τ) :
    submoduleAddSubmonoid y U (matrixInProof_30 ρ ℂ) ∧ ∀ x ∈ integralBound U, matrixInProof_30 ρ ℂ x = 0 → x = 0 := by
  obtain ⟨t, s, i, b, r, r1, r2⟩ := h
  have q : ∀ x, matrixInProof_30 ρ ℂ (comapIdentity (isAdicCompleteIdeal x)) = (Rat.castHom ℂ).mapMatrix (ρ x) := fun x => by rw [comapIdentityEqCastHom, matrixEqCast]; rfl
  refine ⟨fun x m => ⟨fun z m' => sub_eq_zero.1 (singleIdentity_8 ((toLin'.toLinearMap ∘ₗ matrixInProof_14 D.L ℂ).compr₂ (matrixInProof_30 ρ ℂ) -
    ((LinearMap.mul ℂ _).compl₁₂ (matrixInProof_30 ρ ℂ) (matrixInProof_30 ρ ℂ) - ((LinearMap.mul ℂ _).compl₁₂ (matrixInProof_30 ρ ℂ) (matrixInProof_30 ρ ℂ)).flip))
    (fun x a z c => ?_) x m z m'), fun e τ' => ?_⟩, fun x m e => powLeMul_8 fun φ => i (toCMemIntegralBound.1 m φ) (zero_mem U) ?_⟩
  · change matrixInProof_30 ρ ℂ (ad D.L ℂ _ *ᵥ _) - (matrixInProof_30 ρ ℂ _ * matrixInProof_30 ρ ℂ _ - matrixInProof_30 ρ ℂ _ * matrixInProof_30 ρ ℂ _) = 0
    rw [comapIdentityIdentity_33, q, q, q, (b x a).2 z c, map_sub, map_mul, map_mul, sub_self]
  · have addBound : ∀ x, matrixInProof_178 (r x) = matrixInProof_30 ρ ℂ (comapIdentity x) := fun x => (congrArg matrixInProof_178 ((submoduleIff (U := ⊤) (W := LinearMap.eqLocus r (matrixInProof_30 ρ ℝ))).2
      (fun x _ => (r1 x).trans (matrixEqCast_3 ρ x).symm) yMemSubmodule)).trans (matrixIdentity_176 ρ x).symm
    have k : matrixInProof_178 (SiegelModularVarieties.ofRealIdentity τ) * matrixInProof_30 ρ ℂ x - matrixInProof_30 ρ ℂ x * matrixInProof_178 (SiegelModularVarieties.ofRealIdentity τ) = (2 : ℂ) • matrixInProof_30 ρ ℂ (D.ofRealIdentity_2 y *ᵥ x) :=
      integralBoundLeLinearMap (W := LinearMap.eqLocus ((LinearMap.mulLeft ℂ (matrixInProof_178 (SiegelModularVarieties.ofRealIdentity τ)) - LinearMap.mulRight ℂ (matrixInProof_178 (SiegelModularVarieties.ofRealIdentity τ))) ∘ₗ matrixInProof_30 ρ ℂ)
        ((2 : ℂ) • matrixInProof_30 ρ ℂ ∘ₗ (D.ofRealIdentity_2 y).mulVecLin)) (fun x a => by
          have := congrArg matrixInProof_178 (r2 _ (submoduleMembership a))
          rw [two_smul, map_sub, map_mul, map_mul, map_add, addBound, addBound, comapIdentityIdentity_8, ← two_smul ℂ] at this
          exact this) m
    have hRLeY : D.ofRealIdentity_2 y * D.ofRealIdentity_2 y ^ 2 = -D.ofRealIdentity_2 y := (pow_succ' _ 2).symm.trans (comapIdentityIdentity (bijSubMembershipMem t.1.1))
    obtain ⟨c, c0, c1⟩ : ∃ c : ℂ, c ≠ 0 ∧ D.ofRealIdentity_2 y *ᵥ x = c • x := by
      refine e.elim (fun e => ⟨I, I_ne_zero, ?_⟩) fun e => ⟨-I, neg_ne_zero.2 I_ne_zero, ?_⟩ <;>
        rw [← e, mulVec_mulVec, ← smul_mulVec] <;> congr 1 <;>
        simp only [Dt.natDegreeNeEval_2, Dt.pm, mul_neg, mul_smul_comm, mul_add, mul_sub, hRLeY, ← pow_two] <;>
        match_scalars <;> ring_nf <;> norm_num
    rw [c1, map_smul, smul_smul] at k
    rw [show matrixInProof_30 ρ ℂ (τ' ∘ x) = τ'.toRingHom.mapMatrix (matrixInProof_30 ρ ℂ x) by
      ext; simp [matrixInProof_30, Fintype.linearCombination_apply, Matrix.sum_apply], ← map_pow,
      sq0Impl (by rw [← map_mul, mulIdentity_985 s, map_neg, map_one]) (mul_ne_zero two_ne_zero c0) k, map_zero]
  rw [map_zero, pi_eq_sum_univ' (φ ∘ x), map_sum]
  ext i j
  have := congrArg φ (congrFun (congrFun e i) j)
  simp only [matrixInProof_30, Fintype.linearCombination_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply, map_apply, smul_eq_mul,
    mul_comm (x _), ← Rat.smul_def, map_smul, Matrix.zero_apply, map_zero] at this
  simpa [Matrix.sum_apply, mul_comm] using this
theorem ex (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) (hy : y ∈ D.X) : ∃ 𝔢 U, ProjectiveVarietiesCondition_5 (D := D) y U 𝔢 := by
  obtain ⟨U, ⟨n, l, m, σ, s, i⟩, valuationBound⟩ := wellFounded_gt.has_min {U : CoeffConstantZeroCondition D.n | D.SubSubmoduleCondition U y ∧ U ≤ D.aevalEqPolynomial (D.subDep y) ∧
    ∃ (m : ℕ) (σ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] FlipCondition m ℂ), subMembershipSubalgebra y U σ ∧ Set.InjOn σ (integralBound U)} ⟨⊥, inlEqMvPolynomial hy bot_le (by simp), bot_le,
      submoduleAddSubmonoid.algebraMapLeMul (E := ℂ) (σ := 0) (fun _ _ => by simp) fun _ a _ => powLeMul_8 (toCMemIntegralBound.1 a)⟩
  refine ⟨_, U, ⟨valuationPrimesMulVecLin (cenInProof_2 (subDep_10 hy) (zilberPinkConjectureEqToL hy) n) inf_le_left, inf_le_left.trans (zilberPinkConjectureEqToL hy), fun V l' n0 g ρ τ r => ?_⟩,
    valuationPrimesMulVecLin n l, split (subDep_10 hy) (zilberPinkConjectureEqToL hy) n (aBound_25 n.2.1) l, inf_le_right, m, σ, s, i⟩
  have d : ∀ v ∈ U, v ∈ V → v = 0 := fun v a b => finSuccEquivGtScalarColumnImage n l a (l' b).2
  have l2Impl := sup_le l (l'.trans inf_le_left)
  obtain ⟨f, f1⟩ := LinearMap.exists_leftInverse_of_injective ((integralBound V).mkQ ∘ₗ (integralBound U).subtype) (LinearMap.ker_eq_bot'.2
    fun x e => Subtype.ext (powLeMul_8 fun φ => d _ (toCMemIntegralBound.1 x.2 φ) (toCMemIntegralBound.1 ((Quotient.mk_eq_zero _).1 e) φ)))
  obtain ⟨π, p⟩ : ∃ π : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition D.n ℂ, ∀ a ∈ integralBound U, ∀ b ∈ integralBound V, π (a + b) = a :=
    ⟨(integralBound U).subtype ∘ₗ f ∘ₗ (integralBound V).mkQ, fun a c b e => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, map_add, mkQ_apply _ b, (Quotient.mk_eq_zero _).2 e, add_zero]
      exact congrArg Subtype.val (LinearMap.congr_fun f1 ⟨a, c⟩)⟩
  have p' : ∀ b ∈ integralBound V, ∀ a ∈ integralBound U, (1 - π) (b + a) = b := fun b e a c => by
    rw [add_comm, LinearMap.sub_apply, p a c b e]; exact add_sub_cancel_left a b
  have s1 := submoduleAddSubmonoid.ext (σ := σ) s n r.1.1 (l'.trans inf_le_right) p
  have s2 := (isNonarchimedeanIff r).1.ext r.1.1 n (fun u a => cenIff.2 fun v b => by rw [mulVecDotProductEq, cenIff.1 (l' b).2 u a, neg_zero]) p'
  rw [sup_comm] at s2
  refine valuationBound (U ⊔ V) ⟨inlEqMvPolynomial hy (l2Impl.trans (zilberPinkConjectureEqToL hy)) fun x a => sup_le (c := (U ⊔ V).comap (ad D.L ℚ x).mulVecLin)
    (fun v c => mem_sup_left (colLeSpan n x a v c)) fun v c => mem_sup_right (colLeSpan r.1.1 x a v c), l2Impl,
    submoduleAddSubmonoid.algebraMapLeMul (σ := (σ ∘ₗ π).prod (matrixInProof_30 ρ ℂ ∘ₗ (1 - π))) (fun x a => ⟨fun z b => Prod.ext ((s1 x a).1 z b) ((s2 x a).1 z b),
      fun e τ => Prod.ext ((s1 x a).2 e τ) ((s2 x a).2 e τ)⟩) fun x c e => ?_⟩
    (left_lt_sup.2 fun c => n0 (eq_bot_iff.2 fun v a => d v (c a) a))
  obtain ⟨a, measureInProof_2, b, submoduleInProof_8, rfl⟩ := mem_sup.1 (integralBoundIdentity_2 c)
  have e1 : σ (π (a + b)) = σ 0 := (congrArg Prod.fst e).trans σ.map_zero.symm
  have e2 : matrixInProof_30 ρ ℂ ((1 - π) (a + b)) = 0 := congrArg Prod.snd e
  rw [p a measureInProof_2 b submoduleInProof_8] at e1
  rw [add_comm, p' b submoduleInProof_8 a measureInProof_2] at e2
  rw [i measureInProof_2 (zero_mem _) e1, (isNonarchimedeanIff r).2 b submoduleInProof_8 e2, add_zero]

end PureShimura.BinaryPolynomialImpl.idealMvPolynomial_6
