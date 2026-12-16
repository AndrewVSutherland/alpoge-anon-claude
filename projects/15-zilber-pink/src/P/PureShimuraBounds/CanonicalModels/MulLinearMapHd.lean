import P.PureShimuraBounds.CanonicalModels.MulLinearMapOfReal

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.LeOfAddLeLeftIffOfFalseTheory
open PureShimura Matrix Complex PureShimura.L PureShimura.InvariantKernel.A PureShimura.FixedLocusForms.MatrixPosDefCondition Function
open W (IsStarProjectionCondition PrimeMatrixCondition existsFderivContDiff aevalIff_2)
open InvariantKernel (isAlgebraicIff mvPowerSeries_2 MatrixZModCondition ModelClosedConditionCondition)
open AutomorphicForms (adjoinEqA BasisAevalIdentityCondition)
open AutomorphicForms.P (mvPolynomialEqSum arithmeticActionMembership)
variable {D : Dt} {m : ℕ} {E : Fin m → Dt} {π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ} {ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ}
  {x : ∀ j, MatrixMvPolynomialCondition (E j).n ℝ} {y : MatrixMvPolynomialCondition D.n ℝ} {γ : memPts D.n} {g : ∀ j, memPts (E j).n} {N d : ℕ}
variable (ι) in
def polynomialMvPolynomial_6 (x : ∀ j, MatrixMvPolynomialCondition (E j).n ℝ) : MatrixMvPolynomialCondition D.n ℝ := ∑ j, matrixInProof_4 (ι j) *ᵥ x j
variable (D E π ι) in
structure commuteInProof : Prop where
  s : ∀ j, IsStarProjectionCondition (E j)
  h : ∀ j, D.Hom (E j) (π j)
  o : ∀ j, π j * ι j = 1
  z : ∀ i j, i ≠ j → π i * ι j = 0
  p : ∀ y ∈ D.X, ∑ j, matrixInProof_4 (ι j) *ᵥ matrixInProof_4 (π j) *ᵥ y = y
  b : ∀ j, (E j).y₀ = matrixInProof_4 (π j) *ᵥ D.y₀
namespace commuteInProof
variable (c : commuteInProof D E π ι)
include c
theorem o' (j) : matrixInProof_4 (π j) * matrixInProof_4 (ι j) = 1 := by rw [← mulIdentity_4, c.o, matrixEqOne]
theorem z' (i j) (e : i ≠ j) : matrixInProof_4 (π i) * matrixInProof_4 (ι j) = 0 := by rw [← mulIdentity_4, c.z i j e]; exact Matrix.map_zero _ Rat.cast_zero
theorem pPImpl (i) : matrixInProof_4 (π i) *ᵥ polynomialMvPolynomial_6 ι x = x i := sumIdentity_356 (π := fun j => matrixInProof_4 (π j)) (ι := fun j => matrixInProof_4 (ι j)) c.o' c.z' x i
theorem natDegreeEqEval (hy : y ∈ D.X) (φ : ℝ →ₗ[ℚ] ℚ) : ∑ j, ι j *ᵥ π j *ᵥ (φ ∘ y) = φ ∘ y := by
  simp only [← matrixIdentity_24]
  exact (map_sum (φ.compLeft (Fin D.n)) _ _).symm.trans (congrArg (φ ∘ ·) (c.p y hy))
theorem k2Impl (j x) : ad D.L ℚ x * ι j = ι j * ad (E j).L ℚ (π j *ᵥ x) := by
  obtain ⟨G, g1, g2, continuousLinearMapInProof⟩ : ∃ G : CoeffConstantZeroCondition D.n, D.y₀ ∈ submoduleInProof_2 G ∧ (∀ x, ∀ v ∈ G, ad D.L ℚ x *ᵥ v ∈ G) ∧ ∀ v ∈ G, ∑ j, ι j *ᵥ π j *ᵥ v = v := by
    have a : GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.mvPolynomialIdentity_8 D ≤ submoduleInProof_2 (sInf {U | ∀ y ∈ D.X, y ∈ submoduleInProof_2 U}) := Submodule.span_le.2 fun y m => submoduleIff_9.2 fun _ k => k y m
    have b : ∀ V, (∀ y ∈ D.X, y ∈ submoduleInProof_2 V) → sInf {U | ∀ y ∈ D.X, y ∈ submoduleInProof_2 U} ≤ V := fun _ k => sInf_le k
    exact ⟨_, a (Submodule.subset_span mvPolynomialEqSum), fun x _ w => Submodule.mem_comap.1 (b (Submodule.comap (ad D.L ℚ x).mulVecLin _) (fun y m =>
      submoduleIffMatrix.2 (by rw [← matrixIdentity_12]; exact a (GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.idealIdentity_3 _ (Submodule.subset_span m)))) w), fun v m =>
      (LinearMap.sum_apply _ (fun j => (ι j).mulVecLin ∘ₗ (π j).mulVecLin) v).symm.trans (b (LinearMap.eqLocus _ .id)
        (fun y t => toRMemSubmodule.2 fun φ => (LinearMap.sum_apply _ _ _).trans (c.natDegreeEqEval t φ)) m)⟩
  have k1Impl : ∀ x, ∀ v ∈ G, (∀ i, i ≠ j → ad (E i).L ℚ (π i *ᵥ x) *ᵥ π i *ᵥ v = 0) →
      ad D.L ℚ x *ᵥ v = ι j *ᵥ ad (E j).L ℚ (π j *ᵥ x) *ᵥ π j *ᵥ v := fun x v m t => by
    rw [← continuousLinearMapInProof _ (g2 x v m), Finset.sum_eq_single j (fun i _ e => by rw [← mulVecMulVecCharZeroEq ((c.h i).1 x).symm, t i e, mulVec_zero]) (by simp),
      mulVecMulVecCharZeroEq ((c.h j).1 x).symm]
  have sumMemMulCommMem : ∀ v, π j *ᵥ ι j *ᵥ v = v := fun v => by rw [mulVec_mulVec, c.o, one_mulVec]
  have existsEqNegOfNatSmul : ∀ i, i ≠ j → ∀ v, π i *ᵥ ι j *ᵥ v = 0 := fun i e v => by rw [mulVec_mulVec, c.z i j e, zero_mulVec]
  have t : G.map (π j).mulVecLin = ⊤ := ((c.s j).2 _ (by
    rintro u _ ⟨v, m, rfl⟩
    exact ⟨_, g2 (ι j *ᵥ u) v m, (mulVecMulVecCharZeroEq ((c.h j).1 _).symm v).symm.trans (by rw [sumMemMulCommMem]; rfl)⟩)).resolve_left fun e => (c.s j).1 (by
      have : (E j).y₀ ∈ submoduleInProof_2 (G.map (π j).mulVecLin) := by rw [submoduleIdentity_3, c.b j]; exact ⟨_, g1, rfl⟩
      rw [e] at this
      exact (submoduleIff (W := ⊥)).2 (by rintro _ rfl; exact funext fun _ => Rat.cast_zero) this)
  have colIdentity : ∀ u w, ι j *ᵥ ad (E j).L ℚ u *ᵥ w ∈ G := fun u w => by
    obtain ⟨v, m, rfl⟩ := t.ge (Submodule.mem_top (x := w))
    have := g2 (ι j *ᵥ u) v m
    rwa [k1Impl _ v m fun i e => by rw [existsEqNegOfNatSmul i e, valueEqZero, zero_mulVec], sumMemMulCommMem] at this
  have evalEqSuccAbove : ∀ v, ι j *ᵥ v ∈ G := fun v => ((c.s j).2 (G.comap (ι j).mulVecLin) fun u w _ => colIdentity u w).elim (fun e => by
    rw [xEqZero_2 (E j).mem (x := v) (mulVec_injective (funext fun w => ((Submodule.mem_bot ℚ).1 (e.le (colIdentity v w))).trans
      (zero_mulVec w).symm)), mulVec_zero]
    exact zero_mem _) fun e => e.ge trivial
  exact mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, k1Impl x _ (evalEqSuccAbove v) fun i e => by rw [existsEqNegOfNatSmul i e, mulVec_zero], sumMemMulCommMem])
theorem matrixIdentity_41 (j x) : ad D.L ℝ x * matrixInProof_4 (ι j) = matrixInProof_4 (ι j) * ad (E j).L ℝ (matrixInProof_4 (π j) *ᵥ x) :=
  (submoduleIff (W := LinearMap.eqLocus ((mulLinearMap ℝ).flip (matrixInProof_4 (ι j)) ∘ₗ matrixInProof_14 D.L ℝ)
    (mulLinearMap ℝ (matrixInProof_4 (ι j)) ∘ₗ matrixInProof_14 (E j).L ℝ ∘ₗ (matrixInProof_4 (π j)).mulVecLin))).2 (fun x _ =>
      show ad D.L ℝ _ * matrixInProof_4 (ι j) = matrixInProof_4 (ι j) * ad (E j).L ℝ (matrixInProof_4 (π j) *ᵥ _) by rw [matrixIdentity_8, matrixIdentity_12, matrixIdentity_12, ← mulIdentity_4, ← mulIdentity_4, c.k2Impl]) yMemSubmodule
theorem auxData (hy : y ∈ D.X) (j) : matrixInProof_97 (E j) D (matrixInProof_4 (ι j)) (y - matrixInProof_4 (ι j) *ᵥ matrixInProof_4 (π j) *ᵥ y) 1 := by
  have sumMemMulCommMem : ∀ v, matrixInProof_4 (π j) *ᵥ matrixInProof_4 (ι j) *ᵥ v = v := fun v => by rw [mulVec_mulVec, c.o', one_mulVec]
  have a : ∀ x, ad D.L ℝ (matrixInProof_4 (ι j) *ᵥ x) * matrixInProof_4 (ι j) = matrixInProof_4 (ι j) * ad (E j).L ℝ x := fun x => by rw [c.matrixIdentity_41, sumMemMulCommMem]
  have b : ad D.L ℝ (y - matrixInProof_4 (ι j) *ᵥ matrixInProof_4 (π j) *ᵥ y) * matrixInProof_4 (ι j) = 0 := by rw [c.matrixIdentity_41, mulVec_sub, sumMemMulCommMem, sub_self, valueEqZero, Matrix.mul_zero]
  refine ⟨a, b, fun x hx => ?_, LeftInverse.injective (g := (matrixInProof_4 (π j)).mulVec) sumMemMulCommMem, mvPolynomialIdentity_4 fun u v => by
    rw [one_smul, traceIdentity, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, traceIdentity, k3 (c.matrixIdentity_41 j) u,
      Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, a, Matrix.mul_assoc, ← Matrix.mul_assoc (matrixInProof_4 (π j)), c.o', Matrix.one_mul]⟩
  obtain ⟨v, -, rfl, -⟩ := ((mvPolynomialIdentity_8 (E j)).2.2.2.2 _ (mvPolynomialIsHomogeneous_2 (c.h j) hy)).2.2.1 x hx
  have e1 : NormedSpace.exp (ad D.L ℝ (matrixInProof_4 (ι j) *ᵥ v)) * matrixInProof_4 (ι j) = matrixInProof_4 (ι j) * NormedSpace.exp (ad (E j).L ℝ v) :=
    expMemS (subalgebraInProof_22 (matrixInProof_4 (ι j))) (A := ad D.L ℝ (matrixInProof_4 (ι j) *ᵥ v)) (B := ad (E j).L ℝ v) (a v)
  have e0 : ad D.L ℝ (matrixInProof_4 (ι j) *ᵥ v) *ᵥ (y - matrixInProof_4 (ι j) *ᵥ matrixInProof_4 (π j) *ᵥ y) = 0 := by
    rw [mulVecDotProductEq, mulVec_mulVec v, b, zero_mulVec, neg_zero]
  have e2 : _ * _ = _ * _ := expMemS (subalgebraInProof_22 (replicateCol (Fin 1) (y - matrixInProof_4 (ι j) *ᵥ matrixInProof_4 (π j) *ᵥ y))) (A := ad D.L ℝ (matrixInProof_4 (ι j) *ᵥ v))
    (B := 0) (show _ * _ = _ * _ from Matrix.ext fun i _ => (congrFun e0 i).trans (by simp))
  rw [NormedSpace.exp_zero, Matrix.mul_one] at e2
  replace e2 : NormedSpace.exp (ad D.L ℝ (matrixInProof_4 (ι j) *ᵥ v)) *ᵥ (y - matrixInProof_4 (ι j) *ᵥ matrixInProof_4 (π j) *ᵥ y) = y - matrixInProof_4 (ι j) *ᵥ matrixInProof_4 (π j) *ᵥ y :=
    funext fun i => congrFun (congrFun e2 i) 0
  rw [← mulVecMulVecCharZeroEq e1, ← e2, ← mulVec_add, add_sub_cancel]
  exact (connectedComponentInSubsetIsClosed (expMemSubgroup _)).2 y hy
theorem updateEqAdd_2 (j t) : polynomialMvPolynomial_6 ι (update x j t) = matrixInProof_4 (ι j) *ᵥ t + (polynomialMvPolynomial_6 ι x - matrixInProof_4 (ι j) *ᵥ matrixInProof_4 (π j) *ᵥ polynomialMvPolynomial_6 ι x) := by
  rw [c.pPImpl, polynomialMvPolynomial_6, polynomialMvPolynomial_6, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j), update_self,
    add_sub_cancel_left]
  exact congrArg _ (Finset.sum_congr rfl fun i m => by rw [update_of_ne (Finset.ne_of_mem_erase m)])
theorem endInProof_4 (h : ∀ j, x j ∈ (E j).X) : polynomialMvPolynomial_6 ι x ∈ D.X := adjoinEqTop (P := fun u => polynomialMvPolynomial_6 ι u ∈ D.X) (x₀ := fun j => matrixInProof_4 (π j) *ᵥ D.y₀)
  ((congrArg (· ∈ D.X) (c.p _ mvPolynomialEqSum)).mpr mvPolynomialEqSum) fun y j m => (congrArg (· ∈ D.X) (c.updateEqAdd_2 j _)).mpr ((c.auxData m j).mem _ (h j))
theorem arithmeticActionIdentity_52 (a : ArithmeticActionCondition_2 D.L D.y₀ γ) (r : ∀ j, isAlgebraicIff (g j) * π j = π j * isAlgebraicIff γ) (hy : y ∈ D.X) :
    arithmeticAction γ y = polynomialMvPolynomial_6 ι fun j => arithmeticAction (g j) (matrixInProof_4 (π j) *ᵥ y) :=
  (c.p _ (arithmeticActionMembership a hy)).symm.trans (Finset.sum_congr rfl fun j _ => congrArg _ (arithmeticActionEqMatrix (r j) y).symm)
theorem castGtIdentity_7 (r : ∀ j, isAlgebraicIff (g j) * π j = π j * isAlgebraicIff γ) (hy : y ∈ D.X) :
    D.castGt (adjoinEqA D γ) y = ∏ j, (E j).castGt (adjoinEqA (E j) (g j)) (matrixInProof_4 (π j) *ᵥ y) := by
  have pl : ∀ j, (E j).natDegreeNeEval_2 (E j).y₀ * (matrixInProof_4 (π j)).map ofReal = (matrixInProof_4 (π j)).map ofReal * D.natDegreeNeEval_2 D.y₀ := fun j => by
    rw [c.b j]; exact hplImpl (c.h j) _
  have t : D.natDegreeNeEval_2 D.y₀ = D.ofRealIdentity_2 D.y₀ * -((2 : ℂ)⁻¹ • (I • 1 + D.ofRealIdentity_2 D.y₀)) := by
    rw [Dt.natDegreeNeEval_2, mul_neg, mul_smul_comm, mul_add, mul_smul_comm, mul_one, sq]
  generalize -((2 : ℂ)⁻¹ • (I • 1 + D.ofRealIdentity_2 D.y₀)) = T at t
  refine detIdentity_39 (π := fun j => (matrixInProof_4 (π j)).map ofReal) (ι := fun j => (matrixInProof_4 (ι j)).map ofReal) (Y := D.ofRealIdentity_2 D.y₀)
    (T := T * (adjoinEqA D γ * D.e2 (D.co D.y₀ y) * D.natDegreeNeEval_2 D.y₀) - T)
    (fun j => (ofRealIdentity_7 _ _).symm.trans (by rw [c.o']; exact Matrix.map_one _ ofReal_zero ofReal_one))
    (fun i j e => (ofRealIdentity_7 _ _).symm.trans (by rw [c.z' i j e]; exact Matrix.map_zero _ ofReal_zero))
    (fun j => addIdentity_74 (subalgebraInProof_34 (subalgebraInProof_34 (subalgebraInProof_34 (pl j) (algebraMapIdentity_104 (r j))) (by rw [c.b j, hcoImpl (c.h j) mvPolynomialEqSum hy]; exact he2Impl (c.h j) _)) (pl j))
      (mulIdentity_153 mulIdentity_156 (pl j))) (by rw [mul_sub, ← mul_assoc (D.ofRealIdentity_2 _), ← t]; noncomm_ring) ?_
  simp only [Dt.ofRealIdentity_2, comapIdentityEqOfRealHom, ← ofRealIdentity_7]
  refine (map_sum ofRealHom.mapMatrix _ _).symm.trans (congrArg (Matrix.map · ofReal) ?_)
  exact (Finset.sum_congr rfl fun j _ => by rw [k3 (c.matrixIdentity_41 j), evalIdentity_40 (c.h j)]).trans ((sumIdentity_2 _ _).symm.trans (congrArg _ (c.p _ mvPolynomialEqSum)))
theorem pderivGt_4 : ∑ j, existsFderivContDiff (E j) ≤ existsFderivContDiff D := (Nat.le_div_iff_mul_le two_pos).2 (by
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum fun j _ => Nat.div_mul_le_self _ _).trans (rankBound_9 (π := fun j => matrixInProof_4 (π j)) (ι := fun j => matrixInProof_4 (ι j))
    c.o' c.z' fun j => (c.matrixIdentity_41 j _).trans (by rw [← c.b j])))
theorem natAbsLeSubgroup : m ≤ D.n := by
  simpa using (Finset.card_nsmul_le_sum _ _ 1 fun j _ => (FixedLocusForms.ModCastBetaReduceTheory.addIdentity_236 (c.s j)).elim fun _ e => by omega).trans
    (c.pderivGt_4.trans FixedLocusForms.ModCastBetaReduceTheory.finrankDivLeSelfLe)
theorem filterGt_2 (h : ∀ j, (E j).FiniteDimensionalStarCondition (x j)) : D.FiniteDimensionalStarCondition (polynomialMvPolynomial_6 ι x) := (iffSubmoduleMemBot (c.endInProof_4 fun j => (h j).1)).2 fun φ ψ => by
  rw [← c.natDegreeEqEval (c.endInProof_4 fun j => (h j).1) ψ, mulVec_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [mulVecMulVecCharZeroEq (c.k2Impl j _), ← matrixIdentity_24, ← matrixIdentity_24, c.pPImpl, (iffSubmoduleMemBot (h j).1).1 (h j), mulVec_zero]
variable (hd : ∀ j a b, (d : ℚ) * π j a b ∈ (⊥ : Subring ℚ)) (hd' : ∀ j a b, (d : ℚ) * ι j a b ∈ (⊥ : Subring ℚ))
include hd hd'
theorem totalDegreeIffEval (t : 3 ∣ N) (h : γ ∈ D.subMembership (N * (d * d))) (j) : ∃ g ∈ (E j).subMembership N, isAlgebraicIff g * π j = π j * isAlgebraicIff γ :=
  (mvPowerSeries_19 (c.o j) (fun x => by rw [c.k2Impl, mulVec_mulVec, c.o, one_mulVec]) (hd j) (hd' j) (fun γ A a _ e x hx => by
    have := mvPolynomialIsHomogeneous_2 (c.h j) (arithmeticActionMembership a (c.endInProof_4 (valuationEqOne_6 (X := fun i => (E i).X) (fun i => mvPolynomialEqSum) hx)))
    rwa [show matrixInProof_4 (π j) *ᵥ arithmeticAction γ _ = _ from (mulVecMulVecCharZeroEq (show matrixInProof_4 A * matrixInProof_4 (π j) = matrixInProof_4 (π j) * idealIdentity ℝ γ by
      rw [← castIdentity, ← mulIdentity_4, ← mulIdentity_4, e]) _).symm, c.pPImpl, update_self] at this) h
    (FixedLocusForms.SignMulSelfEqNatAbsSubsetConnectedTheory.mulIdentity_85 (t.mul_right _) h _ fun z => by
      rw [Matrix.mul_assoc, (c.h j).1, ← Matrix.mul_assoc, ← c.k2Impl, Matrix.mul_assoc]).symm).imp fun _ u => ⟨u.1, u.2.2⟩
theorem up (h : ∀ j, g j ∈ (E j).subMembership (N * (d * d))) : ∃ γ ∈ D.subMembership N, ∀ j, isAlgebraicIff (g j) * π j = π j * isAlgebraicIff γ := by
  have k : ∀ g : ∀ j, memPts (E j).n, (∀ j, g j ∈ (E j).subMembership (N * (d * d))) → ∃ A, (∀ j, isAlgebraicIff (g j) * π j = π j * A) ∧
      (1 - ∑ j, ι j * π j) * A = 1 - ∑ j, ι j * π j ∧ D.Hom D A ∧ ∀ i j, ∃ m : ℤ, (A - 1) i j = N * m := fun g h => by
    have l : ∀ i, isAlgebraicIff (g i) * π i = π i * (1 + ∑ j, ι j * ((isAlgebraicIff (g j) - 1) * π j)) := fun i => by
      rw [Matrix.mul_add, sumIdentity_131 c.o c.z, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
    refine ⟨_, l, (q2Impl c.o c.z _ _).trans (mul_one _), ⟨fun x => xEqY_41 (π := π) (ι := ι) (fun i => ?_) ?_, fun y hy => ?_⟩, fun a b => ?_⟩
    · rw [← subalgebraInProof_34 (l i) ((c.h i).1 x).symm, ← subalgebraInProof_34 ((c.h i).1 _).symm (l i), ← mulVecMulVecCharZeroEq (l i)]
      exact congrArg (· * π i) (idealIdentityIdentity_3 (la (h i)) _)
    · rw [← mul_assoc, q2Impl c.o c.z, mul_one, mul_add (ad D.L ℚ _), Finset.mul_sum]
      simp only [← Matrix.mul_assoc (ad D.L ℚ _), c.k2Impl, Matrix.mul_assoc (ι _)]
      rw [q2Impl c.o c.z, mul_one, add_mulVec, one_mulVec, sum_mulVec, addIdentity_2, sumIdentity_2]
      simp only [← mulVec_mulVec, fun j => k3 (c.k2Impl j)]
      rw [q2Impl c.o c.z]
    · have e : ∀ j, (Rat.castHom ℝ).mapMatrix (ι j * ((isAlgebraicIff (g j) - 1) * π j)) = matrixInProof_4 (ι j) * ((idealIdentity ℝ (g j) - 1) * matrixInProof_4 (π j)) := fun j =>
        (mulIdentity_4 _ _).trans (by
          rw [mulIdentity_4, show matrixInProof_4 (isAlgebraicIff (g j) - 1) = _ from (map_sub (Rat.castHom ℝ).mapMatrix _ _).trans (congrArg₂ _ (castIdentity _) matrixEqOne)])
      change (Rat.castHom ℝ).mapMatrix _ *ᵥ y ∈ _
      simp only [map_add, map_one, map_sum, e, add_mulVec, one_mulVec, sum_mulVec, ← mulVec_mulVec, sub_mulVec, mulVec_sub,
        Finset.sum_sub_distrib, c.p y hy, add_sub_cancel]
      exact c.endInProof_4 fun j => arithmeticActionMembership (la (h j)) (mvPolynomialIsHomogeneous_2 (c.h j) hy)
    choose t e using fun j => mulIdentity_405 (hd' j) (hd j) (zModEqOne (h j)) a b
    exact ⟨∑ j, t j, by simp only [add_sub_cancel_left, Matrix.sum_apply, e, Int.cast_sum, Finset.mul_sum]⟩
  obtain ⟨A, p1, p2, p3Impl, primrecGtPair⟩ := k g h
  obtain ⟨A', r1, r2, addBound, zMod_4⟩ := k (fun j => (g j)⁻¹) fun j => inv_mem (h j)
  obtain ⟨γ, u, rfl⟩ := aIdentity_55 (xEqY_41 (π := π) (ι := ι) (fun i => by rw [← subalgebraInProof_34 (p1 i) (r1 i), (toSubmoduleInProof _).1, mulIdentity_156])
    (by rw [← mul_assoc, p2, r2, mul_one])) p3Impl addBound primrecGtPair zMod_4
  exact ⟨γ, u, p1⟩
theorem submoduleGtCoeff (d0 : 0 < d) {Γ B} (l : MatrixZModCondition D Γ B) (j) : ∃ Γ', MatrixZModCondition (E j) Γ' (B * (3 * (d * d)) ^ (E j).n ^ 2) ∧
    ∀ a ∈ Γ', ∃ γ ∈ Γ, ∀ i, isAlgebraicIff (update (fun i => (1 : memPts (E i).n)) j a i) * π i = π i * isAlgebraicIff γ := by
  obtain ⟨φ, e⟩ : ∃ φ : ∀ i, memPts (E j).n × memPts D.n →* memPts D.n × memPts (E i).n, ∀ i p,
      φ i p = (p.2, update (fun i => (1 : memPts (E i).n)) j p.1 i) := ⟨fun i => (MonoidHom.snd _ _).prod ((Pi.evalMonoidHom _ i).comp
        ((MonoidHom.mulSingle (fun i => memPts (E i).n) j).comp (MonoidHom.fst _ _))), fun _ _ => rfl⟩
  obtain ⟨S, s⟩ : ∃ S : Subgroup (memPts (E j).n × memPts D.n), ∀ a γ, (a, γ) ∈ S ↔
      ∀ i, isAlgebraicIff (update (fun i => (1 : memPts (E i).n)) j a i) * π i = π i * isAlgebraicIff γ :=
    ⟨⨅ i, (subgroupInProof (π i)).comap (φ i), fun a γ => by simp only [Subgroup.mem_iInf, Subgroup.mem_comap, e]; exact Iff.rfl⟩
  have t : ∀ a ∈ (E j).subMembership (3 * (d * d)), ∃ γ ∈ D.subMembership 3, (a, γ) ∈ S := fun a m => by
    simp only [s]
    exact c.up hd hd' ((forall_update_iff (fun i => (1 : memPts (E i).n)) fun i (a : memPts (E i).n) => a ∈ (E i).subMembership (3 * (d * d))).2
      ⟨m, fun i _ => one_mem _⟩)
  have u := comapDistinct t l.2.1.ne'
  exact ⟨_, maxIdentitySubgroup (fun _ m => (normIff_5.1 m).1) ⟨u.1, u.2.trans l.2.2⟩ (mul_pos three_pos (mul_pos d0 d0)) (dvd_mul_right _ _),
    fun a m => by simpa only [s] using (normIff_5.1 m).2⟩
omit hd hd' in
theorem updateEqArithmeticAction (cn : BasisAevalIdentityCondition) (hx : ∀ i, x i ∈ (E i).X) {j a t} (ht : t ∈ (E j).X) (u : ArithmeticActionCondition_2 D.L D.y₀ γ)
    (r : ∀ i, isAlgebraicIff (update (fun i => (1 : memPts (E i).n)) j a i) * π i = π i * isAlgebraicIff γ) :
    polynomialMvPolynomial_6 ι (update x j (arithmeticAction a t)) = arithmeticAction γ (polynomialMvPolynomial_6 ι (update x j t)) ∧
      (E j).castGt (adjoinEqA (E j) a) t = D.castGt (adjoinEqA D γ) (polynomialMvPolynomial_6 ι (update x j t)) := by
  have v := c.endInProof_4 (valuationEqOne_6 (X := fun i => (E i).X) hx ht)
  rw [c.arithmeticActionIdentity_52 u r v, c.castGtIdentity_7 r v, Finset.prod_eq_single j (fun i _ e => by
    rw [update_of_ne e, show adjoinEqA (E i) 1 = 1 from idealIdentityEqOne]; exact AutomorphicForms.P.castGtEqOne cn (mvPolynomialIsHomogeneous_2 (c.h i) v)) (by simp)]
  simp only [c.pPImpl, update_self, and_true]
  refine congrArg _ (funext fun i => ?_)
  by_cases e : i = j
  · subst e; simp only [update_self]
  · simp only [update_of_ne e, AutomorphicForms.P.arithmeticActionEqEval]
theorem idealInProof (cn : BasisAevalIdentityCondition) (kroneckerMapEqTrace : ModelClosedConditionCondition) (d0 : 0 < d) {Γ B} (l : MatrixZModCondition D Γ B) (j) : ∃ Γ', MatrixZModCondition (E j) Γ' (B * (3 * (d * d)) ^ (E j).n ^ 2) ∧
    ∀ k, ∀ f ∈ submoduleInProof_158 D Γ k, ∀ x, (∀ i, x i ∈ (E i).X) → (fun t => f (polynomialMvPolynomial_6 ι (update x j t))) ∈ submoduleInProof_158 (E j) Γ' k := by
  obtain ⟨Γ', p, q⟩ := c.submoduleGtCoeff hd hd' d0 l j
  refine ⟨Γ', p, fun k f F x hx => And.intro (AutomorphicForms.P.powGtMem ((c.auxData (c.endInProof_4 hx) j).castGtDet kroneckerMapEqTrace F.1) fun t _ => congrArg f (c.updateEqAdd_2 j t))
    fun a m t ht => ?_⟩
  obtain ⟨γ, m, r⟩ := q a m
  obtain ⟨u, v⟩ := c.updateEqArithmeticAction cn hx ht (la (l.1 m)) r
  beta_reduce
  rw [u, v]
  exact F.2 γ m _ (c.endInProof_4 (valuationEqOne_6 (X := fun i => (E i).X) hx ht))
end commuteInProof
end PureShimuraBounds.CanonicalModels.LeOfAddLeLeftIffOfFalseTheory
