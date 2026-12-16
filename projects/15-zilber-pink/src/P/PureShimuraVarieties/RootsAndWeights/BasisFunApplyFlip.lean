import P.PureShimuraBounds.ComplexityPropagation.OfNatLeMono
import P.PureShimuraVarieties.RootsAndWeights.SubmoduleCenCondition
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PureShimuraVarieties.RootsAndWeights.StarOneStar

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.LinearCombinationApplySingleCastTheory
open PureShimura Matrix Finset MvPolynomial PureShimuraBounds.AckLeAckLtAckRightTheory
open PureShimura.Top (dualNumber)
open PureShimura.InvariantKernel (matrixInProof_8)
open PureShimura.LT.M (SchemeBranchSmoothCurveIntegralData Q matrixSumMemEq polynomialIdentity_3)
variable {F G : Sc} {R m n : ℕ} {σ τ υ ι A A' : Type} [CommRing A] [CommRing A']
theorem matrixIff_4 (f : A →+* A') {P : MvPolynomial σ A} (h : matrixInProof_9 R P) : matrixInProof_9 R (map f P) :=
  ⟨(sup_mono (support_map_subset f P)).trans h.1, fun w => coeff_map f P w ▸ algebraMapIff_2 f (h.2 w)⟩
theorem submoduleSupport (f : A →+* A') (i : Function.Injective f) {P : MvPolynomial σ A} (h : matrixInProof_9 R (map f P)) : matrixInProof_9 R P :=
  ⟨(sup_mono (support_map_of_injective P i).ge).trans h.1, fun w => memLiftsLiftsIffCoeffLifts f i (coeff_map f P w ▸ h.2 w)⟩
def matrixInProof_40 (R : ℕ) (M : Matrix τ υ (MvPolynomial σ A)) : Prop := ∀ i j, matrixInProof_9 R (M i j)
theorem derivationCondition_2 (s : valuationSubringArithmeticAction) {M : Matrix τ υ ℂ} (h : subringInProof_5 R M) : subringInProof_5 R (M.map s) := fun i j => algebraMapIff_2 s.toRingHom (h i j)
theorem subringDiagonal [DecidableEq ι] (b : ContainsSpecialLinearImpl R) {v : ι → A} (h : submoduleInProof_32 R v) : subringInProof_5 R (diagonal v) := fun i j => by
  rw [diagonal_apply]; split_ifs; exacts [h i, subringCard (b2Impl b)]
theorem monicXPowAddCTwoNeZero (b : ContainsSpecialLinearImpl R) : IsAlgebraicSubringCondition R Complex.I := ⟨Polynomial.X ^ 2 + Polynomial.C 1, Polynomial.X_pow_add_C_ne_zero two_pos 1,
  Polynomial.natDegree_X_pow_add_C.trans_le (b2Impl b), fun i => le_trans (by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]; split_ifs <;> norm_num) (Int.ofNat_le.2 (b2Impl b (k := 2))), by simp⟩
theorem submoduleCompletionContainsSpecial {A B : Prop} (f : B → A) (b : B) : A ∧ B := ⟨f b, b⟩
variable (g₀ : submoduleCompletion F) (b₀ : ContainsSpecialLinearImpl R)
include g₀ b₀
theorem mulBoundInProof_190 {a c : ℕ} (p : a ≤ R) (q : c ≤ R) : a * c ≤ F R := (ValInvImpTheory.evalGtIdentity b₀ (j := 0) p q).trans (monotoneSubmoduleCompletion g₀ R)
theorem matrixInProof_675 [Fintype σ] [Fintype ι] (c : Fintype.card ι ≤ R) (d : Fintype.card σ ≤ R) {M : Matrix τ ι (MvPolynomial σ A)}
    {N : Matrix ι υ (MvPolynomial σ A)} (u : matrixInProof_40 R M) (v : matrixInProof_40 R N) : matrixInProof_40 (F R) (M * N) := fun i j =>
  matrixInProof_46 (matrixMonomial (c.trans (xLePow_2 8 R)) fun k _ => matrixInProof_99 d (u i k) (v k j) (b2Impl b₀)) (submoduleCompletionMonotoneIterate g₀ b₀ (k := 12))
theorem subringInProof_67 {M N : Matrix τ υ A} (u : subringInProof_5 R M) (v : subringInProof_5 R N) : subringInProof_5 (F R) (M - N) := fun i j => subringCardSubringMono g₀ b₀ (u i j) (v i j)
theorem natAbsProdMembership {x : ℂ} (h : IsAlgebraicSubringCondition R x) {k : ℤ} (l : |k| ≤ R) : IsAlgebraicSubringCondition (F R) (x ^ k) := by
  have p : IsAlgebraicSubringCondition (F R) (x ^ k.natAbs) := by
    simpa using prodMembership_2 g₀ b₀ (s := range k.natAbs) (f := fun _ => x) ((card_range _).trans_le (by rw [Int.abs_eq_natAbs] at l; exact_mod_cast l)) fun _ _ => h
  rcases k.natAbs_eq with e | e
  · rwa [e, zpow_natCast]
  · rw [e, _root_.zpow_neg, zpow_natCast]; exact subringFderivIdentity p
variable (ln : CardCondition_2 F)
include ln
theorem submoduleEqM [Fintype σ] (c : Fintype.card σ ≤ R) {M : Matrix τ σ ℂ} {x : σ → ℂ} (s : subringInProof_5 R M) (v : submoduleInProof_32 R (M *ᵥ x))
    (i : ∀ y, M *ᵥ y = 0 → y = 0) : submoduleInProof_32 (F R) x := by
  obtain ⟨y, e, t, -⟩ := ((ln R σ τ M _ ⊤ b₀ c s v).1 fun _ => ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).2 x rfl
  rwa [← sub_eq_zero.1 (i (y - x) (by rw [mulVec_sub, e, sub_self]))]
theorem submoduleInProof_534 [Fintype σ] [DecidableEq σ] (c : Fintype.card σ ≤ R) {x : σ → ℂ} (i : ∀ y, (∀ T : (σ → ℂ) →ₗ[ℂ] Matrix τ υ ℂ,
    (∀ j, subringInProof_5 R (T (Pi.single j 1))) → subringInProof_5 R (T x) → T y = 0) → y = 0) : submoduleInProof_32 (F R) x := by
  have e : ∀ y l, ((of fun (l : {l : (σ → ℂ) →ₗ[ℂ] ℂ // (∀ j, IsAlgebraicSubringCondition R (l (Pi.single j 1))) ∧ IsAlgebraicSubringCondition R (l x)}) j => l.1 (Pi.single j 1)) *ᵥ y) l =
      l.1 y := fun y l => by
    conv_rhs => rw [pi_eq_sum_univ' y]
    simp only [map_sum, map_smul, mulVec, dotProduct, of_apply, smul_eq_mul, mul_comm (y _)]
  exact submoduleEqM g₀ b₀ ln c (fun l => l.2.1) (fun l => (e x l).symm ▸ l.2.2) fun y h => i y fun T u v => Matrix.ext fun p q =>
    (e y ⟨entryLinearMap ℂ ℂ p q ∘ₗ T, fun j => u j p q, v p q⟩).symm.trans (congrFun h _)
variable [Fintype ι] [DecidableEq ι] (ci : Fintype.card ι ≤ R)
include ci
omit b₀ in
theorem matrixZMod {L : LieLattice n} (s : submoduleInProof_25 R L) {ρ : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] Matrix ι ι ℂ} (lie : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x)
    (gen : ∀ W : Submodule ℂ (MatrixMvPolynomialCondition n ℂ), (∀ u, submoduleInProof_32 R u → subringInProof_5 R (ρ u) → u ∈ W ∧ ∀ x ∈ W, ad L ℂ u *ᵥ x ∈ W) → ∀ x, x ∈ W) (k : Fin n) :
    subringInProof_5 (F^[5] R) (ρ (Pi.single k 1)) := by
  have b := s.1
  obtain ⟨r, hr⟩ : ∃ r : (Fin n × ι × ι → ℂ) →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] Matrix ι ι ℂ, ∀ y v p q, r y v p q = ∑ k, v k * y (k, p, q) :=
    ⟨LinearMap.mk₂ ℂ (fun y v => of fun p q => ∑ k, v k * y (k, p, q)) (fun _ _ _ => Matrix.ext fun _ _ => by simp [mul_add, sum_add_distrib])
      (fun _ _ _ => Matrix.ext fun _ _ => by simp [mul_sum, mul_left_comm]) (fun _ _ _ => Matrix.ext fun _ _ => by simp [add_mul, sum_add_distrib])
      fun _ _ _ => Matrix.ext fun _ _ => by simp [mul_sum, mul_assoc], fun _ _ _ _ => rfl⟩
  have r1 : ∀ y k p q, r y (Pi.single k 1) p q = y (k, p, q) := fun y k p q => (hr _ _ _ _).trans (single_one_dotProduct k fun k => y (k, p, q))
  have submatrixInProof : r (fun i => ρ (Pi.single i.1 1) i.2.1 i.2.2) = ρ := (Pi.basisFun ℂ _).ext fun k => Matrix.ext fun p q => by
    rw [Pi.basisFun_apply, r1]
  have submoduleInProof_2 : ∀ a j v, submoduleInProof_32 (F^[a] R) v → subringInProof_5 (F (F^[a] R)) (r (Pi.single j 1) v) := fun a j v h p q => (hr _ _ _ _).symm ▸
    sumMemMul g₀ (containsSpecialLinear_2 g₀ b a) ((card_fin n).trans_le (s.2.1.trans (up g₀ R 0 a a.zero_le))) h fun _ => submoduleSingle (containsSpecialLinear_2 g₀ b a) j _
  refine fun p q => submoduleInProof_534 g₀ (containsSpecialLinear_2 g₀ b 4) ln (τ := ι) (υ := ι) (x := fun i : Fin n × ι × ι => ρ (Pi.single i.1 1) i.2.1 i.2.2) (by
    simpa using (mulBoundInProof_190 g₀ (factorialBoundIdentity g₀ b) (s.2.1.trans (le1Impl g₀ R)) (mulBoundInProof_190 g₀ b ci ci)).trans (up g₀ R 2 4)) (fun y h => funext fun i => ?_) (k, p, q)
  refine (r1 y i.1 i.2.1 i.2.2).symm.trans (congrFun₂ (show r y _ = 0 from gen (LinearMap.ker (r y)) (fun u u1 primrecGtUnpair => ⟨h (r.flip u)
    (fun j => (submoduleInProof_2 0 j u u1).mono (up g₀ R 1 4)) (show subringInProof_5 _ (r _ u) from submatrixInProof.symm ▸ primrecGtUnpair.mono (up g₀ R 0 4)), fun x (z : r y x = 0) => ?_⟩) _) _ _)
  have e : r y ∘ₗ (ad L ℂ u).mulVecLin = (LinearMap.mulLeft ℂ (ρ u) - LinearMap.mulRight ℂ (ρ u)) ∘ₗ r y := (Pi.basisFun ℂ _).ext fun k => by
    have c := ci.trans (le1Impl g₀ R)
    have v := fun j => submoduleInProof_2 0 j _ (submoduleSingle b k)
    rw [Pi.basisFun_apply]
    exact sub_eq_zero.1 (h (r.flip (ad L ℂ u *ᵥ Pi.single k 1) - (LinearMap.mulLeft ℂ (ρ u) - LinearMap.mulRight ℂ (ρ u)) ∘ₗ
      r.flip (Pi.single k 1)) (fun j => subringInProof_67 g₀ (containsSpecialLinear_2 g₀ b 3) (submoduleInProof_2 2 j _ (submoduleInProof_215 g₀ s u1 (submoduleSingle b k))) (subringInProof_67 g₀ (containsSpecialLinear_2 g₀ b 2)
        (mulMemNonunits g₀ (factorialBoundIdentity g₀ b) c (primrecGtUnpair.mono (le1Impl g₀ R)) (v j)) (mulMemNonunits g₀ (factorialBoundIdentity g₀ b) c (v j) (primrecGtUnpair.mono (le1Impl g₀ R))))) (by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply, submatrixInProof, lie, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, sub_self]
      exact fun _ _ => subringCard (b2Impl (containsSpecialLinear_2 g₀ b 4))))
  exact (LinearMap.congr_fun e x).trans (by rw [LinearMap.comp_apply, z, map_zero])
variable {E : dualNumber} {K : SchemeBranchSmoothCurveIntegralData E} {β : Matrix ι (Fin m) ℂ} {γ : Matrix (Fin m) ι ℂ} (f : LT.M.frameInProof β γ K) (cm : m ≤ R) (sβ : subringInProof_5 R β)
include f cm sβ
omit ci in
theorem mvPolynomialIff_4 {c : Matrix (Fin m) υ ℂ} (h : ∀ t, subringInProof_5 R (β.map (K.s t) * c)) : subringInProof_5 (F R) c := fun i q =>
  submoduleEqM g₀ b₀ ln ((Fintype.card_fin m).trans_le cm) (M := of fun (p : Fin K.d × ι) j => K.s p.1 (β p.2 j)) (x := fun j => c j q)
    (fun p j => derivationCondition_2 _ sβ p.2 j) (fun p => h p.1 p.2 q) (fun y z => by
      rw [← one_mulVec y, ← f.gb, sum_mulVec]
      exact sum_eq_zero fun t _ => by
        rw [Matrix.map_mul, ← mulVec_mulVec, show β.map (K.s t) *ᵥ y = 0 from funext fun p => congrFun z (t, p), mulVec_zero]) i
theorem algebraMapIdentity_5 {X : valuationSubringArithmeticAction → Matrix ι ι ℂ} {c : FlipCondition m ℂ} (q : Q β X c) (s : ∀ σ, subringInProof_5 R (X σ)) : subringInProof_5 (F (F R)) c :=
  mvPolynomialIff_4 g₀ (factorialBoundIdentity g₀ b₀) ln f (cm.trans (le1Impl g₀ R)) (sβ.mono (le1Impl g₀ R)) fun t => (q (K.s t)).symm ▸ mulMemNonunits g₀ b₀ ci (s _) (derivationCondition_2 _ sβ)
theorem mulIdentityCardGt {X : Matrix ι ι ℂ} {c : FlipCondition m ℚ} (s : subringInProof_5 R X) (e : β * matrixInProof_8 c = X * β) : subalgebraInProof_3 (F (F R)) c := fun i j =>
  memLiftsLiftsIffCoeffLifts (Rat.castHom ℂ) Rat.cast_injective (algebraMapIdentity_5 g₀ b₀ ln ci f cm sβ (Q.totalDegreeEqAeval e) (fun σ => derivationCondition_2 σ s) i j)
omit ci in
theorem gam : subringInProof_5 (F R) γ := fun i j => (K.evalEqFderiv (.refl ℂ)).elim fun u _ => memLiftsLiftsIffCoeffLifts (K.s u).toRingHom (K.s u).injective
  (mvPolynomialIff_4 g₀ b₀ ln f cm sβ (c := γ.map (K.s u)) (fun t => by
    rw [f.factorialBoundIdentity]; split_ifs; exacts [subringDiagonal b₀ fun _ => filterIff_2 b₀, fun _ _ => subringCard (b2Impl b₀)]) i j)
omit ln
omit g₀ b₀ ci cm sβ in
theorem detLeCard [Nonempty ι] : K.d ≤ m := by
  have := congrArg trace f.gb
  simp only [trace_sum, Matrix.map_mul, trace_mul_comm (γ.map _), f.ackMembership, trace_one, sum_const, card_fin, Fintype.card_fin, nsmul_eq_mul] at this
  exact (Nat.le_mul_of_pos_right _ (Fintype.card_pos (α := ι))).trans_eq (by exact_mod_cast this)
theorem matrixGtMvPolynomial_2 (subringInProof_509 : subringInProof_5 R γ) (cd : K.d ≤ R) {matrixMvPolynomial_41 : Matrix ι ι (MvPolynomial (ι × ι) ℤ)} (insertSubring : ∀ p q, TotalDegreeCondition R (matrixMvPolynomial_41 p q)) :
    ∃ Ψ : FlipCondition m (MvPolynomial (Fin m × Fin m) ℚ), matrixInProof_40 (F^[7] R) Ψ ∧ ∀ g X, Q β X g →
    Q β (fun σ => matrixMvPolynomial_41.map (MvPolynomial.aeval fun i => X σ i.1 i.2)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := by
  let b : Matrix ι (Fin m) (MvPolynomial (Fin m × Fin m) E) := of fun p q => .C ⟨_, f.submoduleInProof_8 p q⟩
  let c : Matrix (Fin m) ι (MvPolynomial (Fin m × Fin m) E) := of fun p q => .C ⟨_, f.lamBinEntropy p q⟩
  let x : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) E) := of fun p q => .X (p, q)
  choose Ψ h using fun p q => K.mvPolynomialIdentity_266 ((c * matrixMvPolynomial_41.map (MvPolynomial.aeval fun i => (b * x * c) i.1 i.2) * b) p q)
  refine ⟨of Ψ, fun p q => ?_, fun g X k => ?_⟩
  · have n := mulBoundInProof_190 g₀ b₀ cm cm
    have z : ∀ {y : E}, IsAlgebraicSubringCondition R (y : ℂ) → matrixInProof_9 (F R) (C y : MvPolynomial (Fin m × Fin m) E) := fun a =>
      matrixMvPolynomial_4 (subringMono (memLiftsLiftsIffCoeffLifts (algebraMap E ℂ) Subtype.val_injective a) (le1Impl g₀ R))
    have l := fun j => up g₀ R 0 j j.zero_le
    have l1 := fun j (e : 1 ≤ j) => up g₀ R 1 j e
    have s1 : matrixInProof_40 (F^[3] R) (b * x * c) := matrixInProof_675 g₀ (containsSpecialLinear_2 g₀ b₀ 2) ((Fintype.card_fin m).trans_le (cm.trans (l 2)))
      (by simpa using n.trans (l1 2 one_le_two)) (matrixInProof_675 g₀ (factorialBoundIdentity g₀ b₀) ((Fintype.card_fin m).trans_le (cm.trans (l 1))) (by simpa using n)
        (fun _ _ => z (sβ _ _)) fun _ _ => matrixMvPolynomial_2 (b2Impl (factorialBoundIdentity g₀ b₀)) _) fun _ _ => matrixInProof_46 (z (subringInProof_509 _ _)) (l1 2 one_le_two)
    have s2 : matrixInProof_40 (F^[4] R) (matrixMvPolynomial_41.map (aeval fun i => (b * x * c) i.1 i.2)) := fun u v => by
      rw [map_apply, ← aeval_map_algebraMap E]
      exact matrixInProof_46 (matrixBind (by simpa using n.trans (l1 3 (by omega))) ((Fintype.card_prod ι ι).trans_le ((mulBoundInProof_190 g₀ b₀ ci ci).trans
        (l1 3 (by omega)))) (b2Impl (containsSpecialLinear_2 g₀ b₀ 3)) (fun i => s1 i.1 i.2) (matrixInProof_46 (matrixIff_4 _ ⟨(insertSubring u v).1, fun w =>
          subringInProof_14 (K := ℤ) ((insertSubring u v).2 w) (b2Impl b₀)⟩) (l 3))) (submoduleCompletionMonotoneIterate g₀ (containsSpecialLinear_2 g₀ b₀ 3))
    have s3Impl : matrixInProof_40 (F^[6] R) (c * matrixMvPolynomial_41.map (aeval fun i => (b * x * c) i.1 i.2) * b) := matrixInProof_675 g₀ (containsSpecialLinear_2 g₀ b₀ 5) (ci.trans (l 5))
      (by simpa using n.trans (l1 5 (by omega))) (matrixInProof_675 g₀ (containsSpecialLinear_2 g₀ b₀ 4) (ci.trans (l 4)) (by simpa using n.trans (l1 4 (by omega)))
        (fun _ _ => matrixInProof_46 (z (subringInProof_509 _ _)) (l1 4 (by omega))) s2) fun _ _ => matrixInProof_46 (z (sβ _ _)) (l1 5 (by omega))
    refine submoduleSupport (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective ?_
    rw [show map (algebraMap ℚ ℂ) (of Ψ p q) = ∑ t, map ((K.s t).toRingHom.comp (algebraMap E ℂ))
      ((c * matrixMvPolynomial_41.map (aeval fun i => (b * x * c) i.1 i.2) * b) p q) from MvPolynomial.funext fun v => by
        simp only [map_sum, eval_map]; exact h p q v]
    exact matrixInProof_46 (matrixMonomial ((card_fin _).trans_le (cd.trans (l 6))) fun t _ => matrixIff_4 _ (s3Impl p q)) (submoduleCompletionMonotoneIterate g₀ (containsSpecialLinear_2 g₀ b₀ 6))
  convert f.ex (X := fun σ => matrixMvPolynomial_41.map (MvPolynomial.aeval fun i => X σ i.1 i.2)) fun σ τ e => by
    rw [f.detEqFromCols k σ, f.detEqFromCols k τ, matrixSumMemEq f.submoduleInProof_8 e, matrixSumMemEq f.lamBinEntropy e]
  refine Matrix.ext fun p q => (h p q _).trans ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  generalize e : MvPolynomial.eval₂Hom ((K.s t).toRingHom.comp (algebraMap E ℂ)) (fun i : Fin m × Fin m => g i.1 i.2) = θ
  have u : b.map θ = β.map (K.s t) ∧ c.map θ = γ.map (K.s t) ∧ x.map θ = g := by
    refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [← e, b, c, x]
  have v : (b * x * c).map θ = X (K.s t) := by rw [Matrix.map_mul, Matrix.map_mul, u.1, u.2.1, u.2.2, ← f.detEqFromCols k]
  rw [← map_apply (f := θ), Matrix.map_mul, Matrix.map_mul, u.1, u.2.1, ← v]
  generalize b * x * c = y
  rw [show (matrixMvPolynomial_41.map (MvPolynomial.aeval fun i => y i.1 i.2)).map θ = matrixMvPolynomial_41.map (MvPolynomial.aeval fun i => y.map θ i.1 i.2) from
    Matrix.ext fun p q => polynomialIdentity_3 θ _ (matrixMvPolynomial_41 p q)]
omit g₀ b₀ ci f cm sβ
theorem aevalIff_2 (h : WithTopCondition F G) (ln : CardCondition_2 F) : SubmoduleMatrixCondition_4 G := by
  have g := h.1
  refine ⟨fun D J E ι _ _ _ _ _ ρ z R U t ⟨⟨b, s, _⟩, _, _, ci, subalgebraInProof_270⟩ a i k => ?_, fun _ _ _ ι _ _ _ _ _ _ m β _ _ _ _ _ M R X c b ci cm sβ s e => ?_⟩
  · have hTMembership : subringInProof_5 R (MinusculeWeights.fderivEqAdd U) := subringDiagonal b fun p => by
      split_ifs
      exacts [by simpa using subringInProof_14 (K := ℂ) (c := -1) (by simpa using b2Impl b (k := 1)) (b2Impl b), filterIff_2 b]
    have tt : MinusculeWeights.fderivEqAdd U * MinusculeWeights.fderivEqAdd U = 1 := (diagonal_mul_diagonal _ _).trans (congrArg diagonal (funext fun p => by split_ifs <;> simp))
    have e : ∀ y p, ((of fun (p : ι × ι) j => ρ (Pi.single j 1) p.1 p.2) *ᵥ y) p = ρ y p.1 p.2 := fun y p => by
      conv_rhs => rw [pi_eq_sum_univ' y]
      simp only [map_sum, map_smul, mulVec, dotProduct, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm (y _)]
    obtain ⟨y, u, v⟩ := (ln _ _ _ (of fun (p : ι × ι) j => ρ (Pi.single j 1) p.1 p.2) _ ⊤ (containsSpecialLinear_2 g b 2)
      ((Fintype.card_fin _).trans_le (s.1.trans (up g R 0 2))) (fun p j => subringMono (subalgebraInProof_270 j p.1 p.2) (up g R 0 2)) (fun p => by
        rw [e, show (fun j => (t j k : ℂ)) = matrixInProof_8 t *ᵥ Pi.single k 1 from (mulVec_single_one (matrixInProof_8 t) k).symm, ← mul_one (ρ _), ← tt,
          ← mul_assoc, a]
        exact mulMemNonunits g (factorialBoundIdentity g b) (ci.trans (le1Impl g R)) (mulMemNonunits g b ci hTMembership (subalgebraInProof_270 k)) (hTMembership.mono (le1Impl g R)) p.1 p.2)).2 (fun j => t j k) rfl
    have := congrFun (z.inj ((fun j => (y j : ℂ)) - fun j => (t j k : ℂ)) fun σ => by
      rw [show σ ∘ _ = (fun j => (y j : ℂ)) - fun j => (t j k : ℂ) from funext fun j => by simp]
      exact Matrix.ext fun p q => (e _ (p, q)).symm.trans (by rw [mulVec_sub, u, sub_self]; rfl)) i
    exact Rat.cast_injective (α := ℂ) (sub_eq_zero.1 this) ▸ subringMono (v i) (h.valuationBound_10 R 3)
  obtain ⟨K, γ, _, _, k⟩ := MinusculeWeights.S.subfieldInProof_5 M
  exact subringInProof_5.mono (h.valuationBound_10 R 2) (mulIdentityCardGt g b ln ci k.f cm sβ s e)

end PureShimuraBounds.ComplexityBounds.LinearCombinationApplySingleCastTheory
