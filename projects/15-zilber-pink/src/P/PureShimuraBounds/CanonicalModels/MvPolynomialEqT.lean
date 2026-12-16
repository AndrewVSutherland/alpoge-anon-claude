import P.PureShimuraBounds.CanonicalModels.CharZeroCharZeroOfInjectiveAlgebra
import P.PureShimuraBounds.ZariskiClosureBounds.ElimInlCondition
import P.PureShimuraBounds.CongruenceSpans.CheckSynthOrderLtAckRight
import P.PureShimuraBounds.ZariskiClosureBounds.DenIsIntegral
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.SndInvRelIndex

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.DerivationMvPowerSeriesCondition
open PureShimura PureShimura.Dt Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.U PureShimura.FixedLocusForms.MatrixPosDefCondition Submodule
open NormedSpace (exp)
open scoped PureShimura.N.endInProof
variable {H D : Dt} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : MatrixMvPolynomialCondition D.n ℝ} {q : ℚ}

theorem rangeIdentity_2 (c : ad D.L ℝ z * matrixInProof_4 φ = 0) (x : MatrixMvPolynomialCondition H.n ℝ) : exp (ad D.L ℝ (matrixInProof_4 φ *ᵥ x)) *ᵥ z = z := funext fun i => by
  have e : ad D.L ℝ (matrixInProof_4 φ *ᵥ x) *ᵥ z = 0 := by rw [mulVecDotProductEq, mulVec_mulVec, c, zero_mulVec, neg_zero]
  have : _ * _ = _ * _ := expMemS (subalgebraInProof_22 (replicateCol (Fin 1) z)) (A := ad D.L ℝ (matrixInProof_4 φ *ᵥ x)) (B := 0)
    (show _ * _ = _ * _ from Matrix.ext fun i j => (congrFun e i).trans (by simp))
  rw [NormedSpace.exp_zero, Matrix.mul_one] at this
  exact congrFun (congrFun this i) 0
theorem atTopElim (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (c : ad D.L ℝ z * matrixInProof_4 φ = 0) (k : φᵀ * isKillingDistinct D.L ℚ * φ = q • isKillingDistinct H.L ℚ)
    (y u : MatrixMvPolynomialCondition H.n ℝ) : 𝐐[D, matrixInProof_4 φ *ᵥ y + z] (matrixInProof_4 φ *ᵥ u) (matrixInProof_4 φ *ᵥ u) = q * 𝐐[H, y] u u := by
  have t : matrixInProof_21 D.L (matrixInProof_4 φ *ᵥ y + z) * matrixInProof_4 φ = matrixInProof_4 φ * matrixInProof_21 H.L y :=
    addIdentity_74 mulIdentity_156 (mulIdentity_90 _ (powIdentity_80 (by rw [addIdentity_2, Matrix.add_mul, evalIdentity_40 a, c, add_zero])))
  have k' : (matrixInProof_4 φ)ᵀ * isKillingDistinct D.L ℝ * matrixInProof_4 φ = (q : ℝ) • isKillingDistinct H.L ℝ := by
    rw [← FixedLocusForms.subInProof_13.matrixIdentity_296, ← FixedLocusForms.subInProof_13.matrixIdentity_296, show (matrixInProof_4 φ)ᵀ = matrixInProof_4 φᵀ from rfl, ← mulIdentity_4, ← mulIdentity_4, k, FixedLocusForms.subInProof_13.matrixIdentity_93]
  show -((matrixInProof_4 φ *ᵥ u) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ matrixInProof_21 D.L _ *ᵥ matrixInProof_4 φ *ᵥ u) = q * -(u ⬝ᵥ isKillingDistinct H.L ℝ *ᵥ matrixInProof_21 H.L y *ᵥ u)
  rw [mulVecMulVecCharZeroEq t, ← vecMul_transpose _ u, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, k', smul_mulVec, dotProduct_smul,
    smul_eq_mul, mul_neg]

theorem mvPolynomialEqT {F : ℕ → ℕ} (g : submoduleCompletion F) (fractionRingAlgebraMap : SubmoduleIsHomogeneousCondition F) : MatrixSubringCondition_10 (casesZero F) := fun H D φ z M R onePointValuationBound sD smImpl lv sq az hm toExtInProof_25 m0 => by
  obtain ⟨q, matrixInProof_58⟩ := charZeroCharZeroOfInjectiveAlgebra_7 H D φ smImpl hm
  have hq := fun i j => K.OptMemAlgebraicClosureIffTheory.denIsIntegral R _ (K.OptMemAlgebraicClosureIffTheory.algebraMapIff_2 (Rat.castHom ℂ) (sq i j))
  choose k hk using fun i j => Nat.dvd_factorial (φ i j).den_pos ((hq i j).2.2.2.2.2.2 (φ i j) rfl).1
  obtain ⟨A, hA, bAImpl⟩ : ∃ A : Matrix (Fin D.n) (Fin H.n) ℤ, (∀ i j, (A i j : ℚ) = R.factorial * φ i j) ∧
      ∀ i j, |A i j| ≤ (R.factorial * R : ℕ) := ⟨of fun i j => k i j * (φ i j).num, fun i j => by
    rw [of_apply, hk i j]; push_cast; rw [← Rat.den_mul_eq_num]; ring, fun i j => by
    rw [of_apply, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 (Nat.le_of_dvd R.factorial_pos (Dvd.intro_left _ (hk i j).symm)))
      ((hq i j).2.2.2.2.2.2 (φ i j) rfl).2 (abs_nonneg _) (Nat.cast_nonneg _)⟩
  have d0 : (R.factorial : ℚ) ≠ 0 := by positivity
  have subringInProof_12 : A.map (Int.castRingHom ℚ) = (R.factorial : ℚ) • φ := Matrix.ext hA
  have LamIsAlgebraicCondition : A.map (Int.cast : ℤ → ℝ) = (R.factorial : ℝ) • matrixInProof_4 φ := Matrix.ext fun i j => by
    show ((A i j : ℤ) : ℝ) = R.factorial * (φ i j : ℝ)
    exact_mod_cast hA i j
  obtain ⟨a, boundedDegreePolynomial, a1, a2⟩ := kroneckerMapEqTrace (M := R * (R * (R.factorial * R))) (Set.range fun (p : Fin D.n × Fin H.n) i => (D.L.c i * A) p.1 p.2) (by
    rintro _ ⟨p, rfl⟩ i
    show |∑ l, D.L.c i p.1 l * A l p.2| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((R : ℤ) * (R.factorial * R : ℕ)) fun l _ =>
      (abs_mul _ _).trans_le (mul_le_mul (sD.2.1.2 ..) (bAImpl ..) (abs_nonneg _) (Nat.cast_nonneg _))).trans ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ sD.2.1.1) sD.2.1.1
  have e : ∀ (t : MatrixMvPolynomialCondition D.n ℚ) (p : Fin D.n × Fin H.n), ∑ i, ((D.L.c i * A) p.1 p.2 : ℤ) * t i = R.factorial * (ad D.L ℚ t * φ) p.1 p.2 :=
    fun t p => by
      rw [ad, Matrix.sum_mul, Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, hA, Matrix.map_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
  simp only [Set.forall_mem_range, e, mul_eq_zero_iff_left d0] at a1 a2
  replace a1 : ∀ j, ad D.L ℝ (cardIdentity_2 (a j)) * matrixInProof_4 φ = 0 := fun j => by
    rw [cardIdentity_2, matrixIdentity_12, ← mulIdentity_4]
    exact Matrix.ext fun i l => (congrArg Rat.cast (a1 j (i, l))).trans Rat.cast_zero
  replace hq := fun i j => (hq i j).1
  clear hk k e hA sq smImpl
  have n1 : R + 1 ≤ F R := (PureShimuraBounds.N.xLePow_2 (F := ack 6) (k := 9) (R := R) _).trans (g.le R)
  have n2Impl : R.factorial * R ≤ F R := (PureShimuraBounds.N.xLePow_2 (F := ack 6) (k := 9) (R := R) _).trans (g.le R)
  have toNNRealSubmodule : (2 * (R * (R * (R * (R.factorial * R)))) + 1) ^ 2 ^ R ≤ F R := (PureShimuraBounds.N.xLePow_2 (F := ack 6) (k := 9) (R := R) _).trans (g.le R)
  have powBoundInProof_3 : (2 * F R ^ (1 + ((23 + 1) * F R + (23 + 1) + 2) + 1) + 1) ^ ((R + R + R) * R) ≤ casesZero F R :=
    have := PureShimuraBounds.N.aevalEqPolynomial_2 g; PureShimuraBounds.N.xLePow_2 (F := F) (k := 99) (R := R) _
  have fractionRingAlgebraMap := (fractionRingAlgebraMap D R sD).1
  generalize F R = b at n1 n2Impl toNNRealSubmodule powBoundInProof_3 fractionRingAlgebraMap
  have factorialBoundIdentity : 65536 ≤ R := sD.1
  have boundRange := sD.2.1.1
  have oneLeMulOfOneLeOfOneLe_3 := onePointValuationBound.2.1.1
  have t : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
  have r1 : (R : ℝ) + 1 ≤ b ^ 1 := by rw [pow_one]; exact_mod_cast n1
  have al : ∀ {n} {y : MatrixMvPolynomialCondition n ℝ}, MvPolynomialMatrixCondition ℝ R y → ElimInlCondition b 1 y := fun {n y} h i =>
    ((Complex.norm_real (y i)).ge.trans (K.OptMemAlgebraicClosureIffTheory.denIsIntegral R _ (K.OptMemAlgebraicClosureIffTheory.algebraMapIff_2 Complex.ofRealHom (h (i, ())))).1).trans r1
  have subringInProof_19 : ∀ {v : MatrixMvPolynomialCondition D.n ℤ} {c : ℕ}, c ≤ b → (∀ i, |v i| ≤ c) → 𝐐[D, matrixInProof_4 φ *ᵥ H.y₀ + z] (cardIdentity_2 v) (cardIdentity_2 v) ≤ b ^ (23 + 1) := fun l h =>
    rNeEval (by exact_mod_cast (by omega : D.n ≤ b)) t (fun i j k => le_trans (by exact_mod_cast (sD.2.1.2 i j k).trans (lt_add_one _).le) r1)
      (fun i => (abs_add_le _ _).trans (linearMapAddApply (i := 3) t (vandermondeGtDet (i := 1) (j := 1) (by exact_mod_cast (by omega : H.n ≤ b)) (u := matrixInProof_4 φ i)
        (fun j => ((Complex.norm_ratCast (φ i j)).ge.trans (hq i j)).trans r1) (al onePointValuationBound.2.2)) ((al az i).trans (idealBound t (by norm_num)))))
      fun i => by rw [cardIdentityIdentity_2, pow_one]; exact_mod_cast (h i).trans (Nat.cast_le.2 l)
  let v : memPts H.n → Fin H.n ⊕ Fin D.n → MatrixMvPolynomialCondition D.n ℤ := fun γ => Sum.elim (fun j => A *ᵥ γ.1 *ᵥ Pi.single j 1) a
  have evalIff_4 : ∀ (γ : memPts H.n) u, cardIdentity_2 (A *ᵥ γ.1 *ᵥ u) = matrixInProof_4 φ *ᵥ idealIdentity ℝ γ *ᵥ ((R.factorial : ℝ) • cardIdentity_2 u) := fun γ u => by
    rw [cardIdentityCast, cardIdentityCast, LamIsAlgebraicCondition, smul_mulVec, mulVec_smul, mulVec_smul]
  have key : ∀ γ : H.subMembership 3, ∃ δ ∈ D.subMembership 3, ∀ s, ElimInlCondition b (1 + ((23 + 1) * b + (23 + 1) + 2) + 1) (cardIdentity_2 (δ.1 *ᵥ v γ s)) := fun γ => by
    have aevalMemSubmodule := subringIdealIdentity γ.2
    obtain ⟨w, -, hw, -⟩ := PureShimura.InvariantKernel.A.vIdentity_3 AutomorphicForms.P.mvPolynomialEqSum (aevalMemSubmodule.2 _ AutomorphicForms.P.mvPolynomialEqSum)
    have G := expMembership_2 D (matrixInProof_4 φ *ᵥ w)
    have x1 : matrixInProof_4 φ *ᵥ idealIdentity ℝ γ.1 *ᵥ H.y₀ + z = exp (ad D.L ℝ (matrixInProof_4 φ *ᵥ w)) *ᵥ (matrixInProof_4 φ *ᵥ H.y₀ + z) := by
      rw [mulVec_add, rangeIdentity_2 toExtInProof_25, mulVecMulVecCharZeroEq (show exp (ad D.L ℝ (matrixInProof_4 φ *ᵥ w)) * matrixInProof_4 φ = matrixInProof_4 φ * exp (ad H.L ℝ w) from
        expMemS (subalgebraInProof_22 (matrixInProof_4 φ)) (evalIdentity_40 hm w)), hw]
    refine aevalIff_12 (x := matrixInProof_4 φ *ᵥ idealIdentity ℝ γ.1 *ᵥ H.y₀ + z) fractionRingAlgebraMap (by omega) t _ (x1 ▸ G.2 _ m0) (fun s => ?_) (add_mem ?_ ?_)
    · rcases s with j | j
      · have := subringInProof_19 (v := A *ᵥ (1 : memPts H.n).1 *ᵥ Pi.single j 1) n2Impl fun i => by
          rw [Units.val_one, one_mulVec, mulVec_single_one]; exact bAImpl i j
        rw [evalIff_4, idealIdentityEqOne, one_mulVec, atTopElim hm toExtInProof_25 matrixInProof_58, ← idealIdentityMulVecMulVecEq aevalMemSubmodule.1, ← atTopElim hm toExtInProof_25 matrixInProof_58, ← evalIff_4] at this
        exact this
      · have := subringInProof_19 toNNRealSubmodule (boundedDegreePolynomial j)
        rw [← idealIdentityMulVecMulVecEq G.1, ← x1, rangeIdentity_2 (a1 j)] at this
        exact this
    · rw [show H.y₀ = ∑ j, (H.y₀ j / R.factorial) • ((R.factorial : ℝ) • cardIdentity_2 (Pi.single j 1)) from funext fun i => by
        simp [Finset.sum_apply, Pi.single_apply, R.factorial_ne_zero], mulVec_sum, mulVec_sum]
      exact sum_mem fun j _ => by
        rw [mulVec_smul (idealIdentity ℝ γ.1), mulVec_smul (matrixInProof_4 φ), ← evalIff_4]; exact smul_mem _ _ (subset_span ⟨.inl j, rfl⟩)
    refine (submoduleIff (U := PureShimura.N.endInProof.constantCoeffEqAdd (span ℝ (Set.range fun s => cardIdentity_2 (v γ s))))).2 (fun _ => id) (toRMemSubmodule.2 fun f => ?_)
    obtain ⟨c, hc⟩ := a2 (f ∘ z) fun p => by
      have := congrFun (matrixIdentityMapNegEq (L := D.L) f z (φ *ᵥ Pi.single p.2 1)) p.1
      rw [← matrixIdentity_8, mulVec_mulVec, toExtInProof_25, zero_mulVec, mulVec_mulVec, mulVec_single_one] at this
      exact this.symm.trans (map_zero f)
    rw [hc]
    exact sum_mem fun j _ => smul_mem _ _ (show cardIdentity_2 (a j) ∈ span ℝ (Set.range fun s => cardIdentity_2 (v γ s)) from subset_span ⟨.inr j, rfl⟩)
  choose δ d1 d2 using key
  let Γ : Subgroup (memPts H.n) :=
    { carrier := {γ ∈ H.subMembership 3 | ∃ γ' ∈ D.subMembership M, algebraMapIffMul γ' * φ = φ * algebraMapIffMul γ ∧ ∀ t, ad D.L ℚ t * φ = 0 → algebraMapIffMul γ' *ᵥ t = t}
      mul_mem' := fun ⟨m, _, a, e, f⟩ ⟨m', _, a', e', f'⟩ => ⟨mul_mem m m', _, mul_mem a a', FixedLocusForms.subInProof_13.mulIdentity_398 e e', fun t c =>
        (congrArg (· *ᵥ t) (idealIdentityIdentity_2 _ _)).trans ((mulVec_mulVec ..).symm.trans ((congrArg _ (f' t c)).trans (f t c)))⟩
      one_mem' := ⟨one_mem _, 1, one_mem _, by simp [algebraMapIffMul], fun t _ => by simp [algebraMapIffMul]⟩
      inv_mem' := fun ⟨m, γ', a, e, f⟩ => ⟨inv_mem m, _, inv_mem a, FixedLocusForms.subInProof_13.mulIdentity_377 e, fun t c => (congrArg _ (f t c).symm).trans
        ((mulVec_mulVec ..).trans ((congrArg (· *ᵥ t) (idealIdentityIdentity γ').2).trans (one_mulVec t)))⟩ }
  obtain ⟨i1Impl, i2Impl⟩ := PureShimura.InvariantKernel.R.comapDistinct Γ (H.subMembership 3) (b ^ (1 + ((23 + 1) * b + (23 + 1) + 2) + 1))
    (fun γ (p : ((Fin H.n ⊕ Fin D.n) ⊕ Fin D.n) × Fin D.n) => p.1.elim (fun s => (δ γ).1 *ᵥ v γ s) (fun i j => (δ γ).1 i j % M) p.2) (by
      rintro γ ⟨s | i, j⟩
      · rw [Nat.cast_pow]; exact (congrArg abs (cardIdentityIdentity_2 _ j)).ge.trans (d2 γ s j)
      have M0 : (0 : ℤ) < M := Nat.cast_pos.2 lv.1
      have := (abs_of_nonneg (Int.emod_nonneg ((δ γ).1 i j) M0.ne')).trans_le ((Int.emod_lt_of_pos _ M0).le.trans
        (Nat.cast_le.2 ((lv.2.2.trans (by omega : R ≤ b)).trans (Nat.le_self_pow (Nat.succ_ne_zero (1 + ((23 + 1) * b + (23 + 1) + 2))) b))))
      exact_mod_cast this) fun γ γ' h => by
      have h1 : ∀ s, ((δ γ)⁻¹ * δ γ').1 *ᵥ v γ' s = v γ s := fun s => by
        rw [Units.val_mul, ← mulVec_mulVec, ← show (δ γ).1 *ᵥ v γ s = (δ γ').1 *ᵥ v γ' s from funext fun j => congrFun h (.inl s, j),
          mulVec_mulVec, (δ γ).inv_mul, one_mulVec]
      refine ⟨mul_mem γ.2 (inv_mem γ'.2), (δ γ)⁻¹ * δ γ', ((canonicalHeights D M).1 _).2 ⟨(((canonicalHeights D 3).1 _).1
        (mul_mem (inv_mem (d1 γ)) (d1 γ'))).1, fun i j => ?_⟩, ?_, fun t c => ?_⟩
      · rw [Units.val_mul, ← (δ γ).inv_mul, ← mul_sub, Matrix.mul_apply]
        exact Finset.dvd_sum fun l _ => (Int.ModEq.dvd (show (δ γ).1 l j % M = (δ γ').1 l j % M from congrFun h (.inr l, j))).mul_left _
      · generalize (δ γ)⁻¹ * δ γ' = ε at h1
        have h2 : ε.1 * A * γ'.1.1 = A * γ.1.1 := ext_of_mulVec_single fun j => by
          rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact h1 (.inl j)
        have h3 : ε.1 * A = A * (γ.1 * γ'.1⁻¹).1 := by
          rw [Units.val_mul, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc, γ'.1.mul_inv, Matrix.mul_one]
        have : (ε.1 * A).map (Int.castRingHom ℚ) = (A * (γ.1 * γ'.1⁻¹).1).map (Int.castRingHom ℚ) := by rw [h3]
        rw [Matrix.map_mul, Matrix.map_mul, subringInProof_12, Matrix.mul_smul, Matrix.smul_mul] at this
        exact smul_right_injective _ d0 this
      obtain ⟨c, rfl⟩ := a2 t fun p => by rw [c]; rfl
      rw [mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => (mulVec_smul ..).trans (congrArg _ (funext fun i => ?_))
      exact ((Int.castRingHom ℚ).map_mulVec _ (a j) i).symm.trans (congrArg Int.cast (congrFun (h1 (.inr j)) i))
  refine ⟨Γ, ⟨fun _ m => m.1, i1Impl, i2Impl.trans (le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) ?_) powBoundInProof_3)⟩, fun _ m => m.2⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  exact Nat.mul_le_mul (by omega) boundRange

end PureShimuraBounds.CanonicalModels.DerivationMvPowerSeriesCondition
