import P.SpecialClosureComplexity.AuxiliaryModularForms.ValuationConditionLieCondition
import P.PureShimuraVarieties.HermitianSymmetricDomains.CardGtPts
import P.SpecialClosureComplexity.Eigenspaces.DetNeAlgebraMap
import P.PureShimuraVarieties.AdelicGaloisAction.ExistsIso
import P.PureShimuraVarieties.AdelicGaloisAction.DenMapMulVec
import P.PureShimuraVarieties.GeneralPosition.RootSetCharpoly
import P.PureShimuraVarieties.HermitianSymmetricDomains.StatementEqProofType2

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.SpecialClosureComplexity PureShimura.E.TraceCompCommExtIffMulVecTheory PureShimura.Top.U Module
section
variable {A B : Type} [Field A] [Field B] [Algebra A B] {ι κ μ : Type} [Fintype ι]
variable (A) in
theorem mulIdentity_235 (y : ι → B) : ∃ (κ : Type) (s : Finset κ) (c : κ → B) (φ : κ → B →ₗ[A] A),
    ∀ i, y i = ∑ k ∈ s, c k * algebraMap A B (φ k (y i)) := by
  classical
  have b := Basis.ofVectorSpace A B
  exact ⟨_, Finset.univ.biUnion fun i => (b.repr (y i)).support, b, b.coord, fun i =>
    (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
        (by simp [Algebra.smul_def, mul_comm]))⟩
theorem algebraMapEqMul_6 (φ : B →ₗ[A] A) (a : A) (x : B) : φ (algebraMap A B a * x) = a * φ x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]
theorem iffSubmoduleSpan {V : Submodule A (ι → A)} {y : ι → B} :
    y ∈ Submodule.span B ((algebraMap A B ∘ ·) '' (V : Set (ι → A))) ↔ ∀ φ : B →ₗ[A] A, φ ∘ y ∈ V := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ V) (funext fun i => ((mul_comm _ _).trans (algebraMapEqMul_6 φ (x i) 1).symm).trans
        (congrArg φ (mul_one _)))).mp (V.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ V) (funext fun i => φ.map_zero)).mpr V.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ V) (funext fun i => φ.map_add _ _)).mpr (V.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft A c)
  · obtain ⟨κ, s, c, φ, e⟩ := mulIdentity_235 A y
    rw [show y = ∑ k ∈ s, c k • (algebraMap A B ∘ (φ k ∘ y)) from funext fun i => (e i).trans (by simp)]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (φ k), rfl⟩)
theorem xMemV {V : Submodule A (ι → A)} {x : ι → A}
    (h : algebraMap A B ∘ x ∈ Submodule.span B ((algebraMap A B ∘ ·) '' (V : Set (ι → A)))) : x ∈ V := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap A B).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap A B).injective)
  exact (congrArg (· ∈ V) (funext fun i => LinearMap.congr_fun e (x i))).mp (iffSubmoduleSpan.1 h φ)
theorem castHomIdentity_2 (φ : B →ₗ[A] A) (M : Matrix κ ι A) (y : ι → B) : φ ∘ (M.map (algebraMap A B) *ᵥ y) = M *ᵥ (φ ∘ y) :=
  funext fun i => by simp [mulVec, dotProduct, algebraMapEqMul_6]
theorem algebraMapEqMul_2 (φ : B →ₗ[A] A) (M : Matrix κ ι A) (X : Matrix ι μ B) : (M.map (algebraMap A B) * X).map φ = M * X.map φ :=
  Matrix.ext fun i j => by simp [mul_apply, algebraMapEqMul_6]
theorem algebraMapEqMul_3 (φ : B →ₗ[A] A) (X : Matrix μ ι B) (M : Matrix ι κ A) : (X * M.map (algebraMap A B)).map φ = X.map φ * M :=
  Matrix.ext fun i j => by simp [mul_apply, mul_comm (X _ _), algebraMapEqMul_6, mul_comm (φ _)]
end

variable {n m : ℕ} {L : LieLattice n} {K : Type} [Field K] {V N I : adjoinFiniteDimensional n K} {x y a b : MatrixMvPolynomialCondition n K} {g ε ε' X : FlipCondition n K}
theorem subDepIff : x ∈ inlEqMvPolynomial L V ↔ ∀ b ∈ V, ad L K x *ᵥ b ∈ V := by
  simp only [inlEqMvPolynomial, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun b _ => by rw [mulVecDotProductEq b, neg_mem_iff]
theorem submoduleInfEqRight : inlEqMvPolynomial L V = ⊤ ↔ ∀ x, ∀ b ∈ V, ad L K x *ᵥ b ∈ V := by simp only [Submodule.eq_top_iff', subDepIff]
theorem lieSub_8 : Lie.Sub L (inlEqMvPolynomial L V) := fun x u y v => subDepIff.2 fun b w => by
  rw [Lie.colIdentity, mulIdentity_3, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_mem (subDepIff.1 u _ (subDepIff.1 v b w)) (subDepIff.1 v _ (subDepIff.1 u b w))
theorem linearMapIff_2 (i : ε * ε = ε) : x ∈ LinearMap.range ε.mulVecLin ↔ ε *ᵥ x = x :=
  ⟨fun ⟨y, e⟩ => by rw [← e, mulVecLin_apply, mulVec_mulVec, i], fun e => ⟨x, e⟩⟩
theorem polynomialIdentity_9 (c : ε ∈ prodGt L K) (x y : MatrixMvPolynomialCondition n K) : ε *ᵥ ad L K x *ᵥ y = ad L K x *ᵥ ε *ᵥ y := by
  rw [mulVec_mulVec, mvPolynomialIff_2.1 c, mulVec_mulVec]
theorem mulVecMulVecPolynomialIdentityEq (c : ε ∈ prodGt L K) (x y : MatrixMvPolynomialCondition n K) : ad L K (ε *ᵥ x) *ᵥ y = ad L K x *ᵥ ε *ᵥ y := by
  rw [polynomialEqCastHom c, ← mulVec_mulVec, polynomialIdentity_9 c]
theorem vEqLinearMap (c : ε ∈ prodGt L K) (i : ε * ε = ε) (h : IsComplToBilinCondition L (LinearMap.range ε.mulVecLin)) (z : V ≠ ⊥)
    (l : V ≤ LinearMap.range ε.mulVecLin) (k : ∀ x, ε *ᵥ x ∈ inlEqMvPolynomial L V) : V = LinearMap.range ε.mulVecLin :=
  l.antisymm (h.2 ⟨z, submoduleInfEqRight.2 fun x b u => by
    have := subDepIff.1 (k x) b u
    rwa [mulVecMulVecPolynomialIdentityEq c, (linearMapIff_2 i).1 (l u)] at this⟩ l)
theorem comapBound {S : Set (FlipCondition n K)} (h : ∀ g ∈ S, ∀ v ∈ V, g *ᵥ v ∈ V) (m : g ∈ Algebra.adjoin K S) : ∀ v ∈ V, g *ᵥ v ∈ V := by
  induction m using Algebra.adjoin_induction with
  | mem g m => exact h g m
  | algebraMap c => exact fun v u => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem c u
  | add a b _ _ p q => exact fun v u => by rw [add_mulVec]; exact add_mem (p v u) (q v u)
  | mul a b _ _ p q => exact fun v u => by rw [← mulVec_mulVec]; exact p _ (q v u)
theorem matrixSingle_3 {R S : Type} [CommRing R] [CommRing S] {L' : LieLattice m} (f : R →+* S) {P : Matrix (Fin n) (Fin m) R} (l : SubalgebraMatrixCondition_2 L' L P) :
    SubalgebraMatrixCondition_2 L' L (P.map f) := fun y => by
  have e : ∀ i, P.map f * matrixInProof_14 L' S (Pi.single i 1) = matrixInProof_14 L S (P.map f *ᵥ Pi.single i 1) * P.map f := fun i => by
    have := congrArg (·.map f) (l (Pi.single i 1))
    simp only [Matrix.map_mul, algebraMapIdentity_2, mapMatrixIdentity] at this
    rwa [show f ∘ Pi.single i 1 = Pi.single i 1 from funext fun a => by by_cases q : a = i <;> simp [Pi.single_apply, q]] at this
  rw [matrixIdentity_13, matrixIdentity_13, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
variable [CharZero K]
theorem mvPolynomialIdentity_44 {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') {a b : Type} (A : Matrix a b ℚ) : (mvPolynomialInProof_5 K A).map f = mvPolynomialInProof_5 K' A :=
  Matrix.ext fun _ _ => map_ratCast f _
theorem mapRatCastCoeffIdentityEq {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') (x : MatrixMvPolynomialCondition n ℚ) : f ∘ subIffIdeal K x = subIffIdeal K' x :=
  funext fun _ => map_ratCast f _
theorem coeffIdentity_19 {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') (c : X ∈ prodGt L K) : X.map f ∈ prodGt L K' := xMemProdGt fun x => by
  rw [← mvPolynomialIdentity_44 f, ← Matrix.map_mul, ← Matrix.map_mul, ← mvPolynomialIdentity_24, mvPolynomialIff_2.1 c]
theorem xMemSubmodule_10 (h : X ∈ prodGt L K) : X ∈ Submodule.span K (mvPolynomialInProof_5 K '' (prodGt L ℚ : Set (FlipCondition n ℚ))) := by
  obtain ⟨κ, s, c, φ, e⟩ := mulIdentity_235 ℚ fun p : Fin n × Fin n => X p.1 p.2
  rw [show X = ∑ k ∈ s, c k • mvPolynomialInProof_5 K (X.map (φ k)) from Matrix.ext fun i j => (e (i, j)).trans (by simp [mvPolynomialInProof_5, Matrix.sum_apply])]
  refine sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, mvPolynomialIff_2.2 fun x => ?_, rfl⟩)
  rw [← algebraMapEqMul_3, ← algebraMapEqMul_2]
  have := mvPolynomialIff_2.1 h (subIffIdeal K x)
  rw [mvPolynomialIdentity_24] at this
  exact congrArg (·.map (φ k)) this
theorem xMemS_2 {S : Submodule K (FlipCondition n K)} (k : ∀ ω ∈ prodGt L ℚ, mvPolynomialInProof_5 K ω ∈ S) (h : X ∈ prodGt L K) : X ∈ S :=
  (Submodule.span_le.2 (Set.image_subset_iff.2 k)) (xMemSubmodule_10 h)
theorem commuteInProof_22 (k : ∀ ω ∈ prodGt L ℚ, g * mvPolynomialInProof_5 K ω = mvPolynomialInProof_5 K ω * g) (h : X ∈ prodGt L K) : g * X = X * g :=
  xMemS_2 (S := LinearMap.eqLocus (LinearMap.mulLeft K g) (LinearMap.mulRight K g)) k h
theorem vMembership_11 (k : ∀ ω ∈ prodGt L ℚ, ∀ v ∈ V, mvPolynomialInProof_5 K ω *ᵥ v ∈ V) (h : X ∈ prodGt L K) : ∀ v ∈ V, X *ᵥ v ∈ V :=
  show X ∈ E.ContinuousOnPiNormIntLeOneTheory.submoduleInProof_31 (V : Set _) V from xMemS_2 k h
theorem yMemSubmodule_4 {D : Dt} {U : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n K} (h : ∀ t ∈ U, ad D.L K (subIffIdeal K t) *ᵥ y = 0) :
    y ∈ Submodule.span K (subIffIdeal K '' (D.cenImpl U : Set _)) := submoduleIff_3.2 fun φ => cenIff.2 fun t u => by
  rw [← castHomIdentity_2]
  have := h t u
  rw [mvPolynomialIdentity_24] at this
  exact (congrArg (φ ∘ ·) this).trans (funext fun _ => φ.map_zero)
variable {J : MatrixMvPolynomialCondition n ℝ} (hJImpl : J ∈ pts L)
include hJImpl
theorem continuousLinearMapProj (h : inlEqMvPolynomial L N = ⊤) : ∃ ε ∈ prodGt L K, ε * ε = ε ∧ LinearMap.range ε.mulVecLin = N := by
  letI := LT.mulMemToSubmodule L K; letI := LT.la L K
  haveI := LT.letIInProof_2 L K hJImpl
  let N' : LieIdeal K (MatrixMvPolynomialCondition n K) := ⟨N, fun {x b} u => submoduleInfEqRight.1 h x b u⟩
  obtain ⟨M, c⟩ := exists_isCompl N'
  have c' : IsCompl N M.toSubmodule := LieSubmodule.isCompl_toSubmodule.2 c
  let f := N.subtype ∘ₗ N.linearProjOfIsCompl _ c'
  have f1 : ∀ x ∈ N, f x = x := fun x u => congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left c' ⟨x, u⟩)
  have f2 : ∀ x ∈ M, f x = 0 := fun x u => congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_right c' ⟨x, u⟩)
  have f3Impl : ∀ x, f x ∈ N := fun x => Subtype.prop _
  have e : ∀ z, LinearMap.toMatrix' f *ᵥ z = f z := LinearMap.toMatrix'_mulVec _
  refine ⟨LinearMap.toMatrix' f, mvPolynomialIff_2.2 fun x => ext_iff_mulVec.2 fun z => ?_, ext_iff_mulVec.2 fun z => by
    rw [← mulVec_mulVec, e, e, f1 _ (f3Impl z)], le_antisymm (fun _ ⟨z, w⟩ => ((e z).symm.trans w) ▸ f3Impl z) fun z w => ⟨z, (e z).trans (f1 z w)⟩⟩
  obtain ⟨u, hu, v, hvImpl, rfl⟩ := Submodule.mem_sup.1 (c'.sup_eq_top.ge (Submodule.mem_top (x := z)))
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, mulVec_add, map_add, map_add, f1 u hu, f2 v hvImpl, f1 _ (submoduleInfEqRight.1 h x u hu),
    f2 (ad L K x *ᵥ v) (M.lie_mem (x := x) hvImpl), add_zero, add_zero]
theorem mulIdentity_344 [IsAlgClosed K] (c : ε ∈ prodGt L K) (i : ε * ε = ε) (h : IsComplToBilinCondition L (LinearMap.range ε.mulVecLin)) (u : X ∈ prodGt L K) :
    ∃ z : K, ε * X = z • ε := by
  have k : ∀ v ∈ LinearMap.range ε.mulVecLin, X.mulVecLin v ∈ LinearMap.range ε.mulVecLin := fun v w => (linearMapIff_2 i).2 (by
    rw [mulVecLin_apply, mulVec_mulVec, mulIdentity_40 hJImpl c u, ← mulVec_mulVec, (linearMapIff_2 i).1 w])
  haveI := Submodule.nontrivial_iff_ne_bot.2 h.1.1
  obtain ⟨z, e⟩ := End.exists_eigenvalue (X.mulVecLin.restrict k)
  obtain ⟨v, e1, e2⟩ := e.exists_hasEigenvector
  have e3Impl : X *ᵥ v.1 = z • v.1 := congrArg Subtype.val (End.mem_eigenspace_iff.1 e1)
  have := vEqLinearMap (V := LinearMap.range ε.mulVecLin ⊓ End.eigenspace X.mulVecLin z) c i h
    ((Submodule.ne_bot_iff _).2 ⟨v.1, ⟨v.2, End.mem_eigenspace_iff.2 e3Impl⟩, fun z => e2 (Subtype.ext z)⟩) inf_le_left fun x =>
      subDepIff.2 fun b w => ⟨submoduleInfEqRight.1 h.1.2 _ b w.1, End.mem_eigenspace_iff.2 (by
        rw [mulVecLin_apply, polynomialIdentity_9 u, show X *ᵥ b = z • b from End.mem_eigenspace_iff.1 w.2, mulVec_smul])⟩
  refine ⟨z, ext_iff_mulVec.2 fun y => ?_⟩
  rw [mulIdentity_40 hJImpl c u, ← mulVec_mulVec, smul_mulVec]
  exact End.mem_eigenspace_iff.1 (this.ge ⟨y, rfl⟩).2
theorem vEqTop (h : ∀ ε ∈ prodGt L K, ε * ε = ε → IsComplToBilinCondition L (LinearMap.range ε.mulVecLin) → ∀ x, ε *ᵥ x ∈ V) : V = ⊤ := by
  let N : adjoinFiniteDimensional n K := sSup {W | inlEqMvPolynomial L W = ⊤ ∧ W ≤ V}
  have n1 : inlEqMvPolynomial L N = ⊤ := submoduleInfEqRight.2 fun x => (sSup_le (a := N.comap (ad L K x).mulVecLin) fun W w b u =>
    (le_sSup w : W ≤ N) (submoduleInfEqRight.1 w.1 x b u))
  obtain ⟨ε, c, i, r⟩ := continuousLinearMapProj hJImpl n1
  by_cases z : LinearMap.ker ε.mulVecLin = ⊥
  · exact top_le_iff.1 ((r.symm.trans (LinearMap.ker_eq_bot_iff_range_eq_top.1 z)).ge.trans (sSup_le fun _ w => w.2))
  obtain ⟨M, l, m⟩ := exists_minimal_le_of_wellFoundedLT (fun V : adjoinFiniteDimensional n K => V ≠ ⊥ ∧ inlEqMvPolynomial L V = ⊤) _ ⟨z, submoduleInfEqRight.2 fun x b
    (u : ε *ᵥ b = 0) => show ε *ᵥ _ = 0 by rw [polynomialIdentity_9 c, u, mulVec_zero]⟩
  obtain ⟨ε', c', i', r'⟩ := continuousLinearMapProj hJImpl m.1.2
  have : M ≤ N := le_sSup ⟨m.1.2, r' ▸ fun _ ⟨x, e⟩ => e ▸ h ε' c' i' (r' ▸ m) x⟩
  exact absurd (eq_bot_iff.2 fun x u => ((linearMapIff_2 i).1 (r.ge (this u))).symm.trans (l u)) m.1.1
omit hJImpl
open Polynomial in
theorem endIsSemisimple_8 {D : Dt} {x : MatrixMvPolynomialCondition D.n ℝ} (p : x ∈ pts D.L) {t : MatrixMvPolynomialCondition D.n ℚ} (h : ad D.L ℝ x *ᵥ isAdicCompleteIdeal t = 0) :
    End.IsSemisimple (toLinAlgEquiv' (ad D.L K (subIffIdeal K t))) := by
  have z : minpoly ℚ (ad D.L ℚ t) ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
  obtain ⟨P, s, k, d⟩ : ∃ P : ℚ[X], Squarefree P ∧ ∃ k, minpoly ℚ (ad D.L ℚ t) ∣ P ^ k := by
    obtain ⟨P, k, s, -, d⟩ := exists_squarefree_dvd_pow_of_ne_zero z
    exact ⟨P, s, k, d⟩
  have c : ad D.L ℝ x * ad D.L ℝ (isAdicCompleteIdeal t) = ad D.L ℝ (isAdicCompleteIdeal t) * ad D.L ℝ x := sub_eq_zero.1 (by rw [← mulIdentity_3, h, valueEqZero])
  have e : aeval (ad D.L ℚ t) P = 0 := Matrix.map_injective (Rat.cast_injective (α := ℂ)) (AdelicGaloisAction.ExistsEvalEqIffExistsEqMulSelfTheory.equivPerm_3 p.2 (A := ad D.L ℝ (isAdicCompleteIdeal t)) (by
      rw [mul_neg, neg_mul, ← mul_assoc, mulIdentity_13, neg_mul, mul_assoc, mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul, (Commute.pow_left c 2).eq]) fun μ v u => by
    have u' : (ad D.L ℚ t).map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v := by rw [← u, matrixIdentity_12]; rfl
    have e1 := AdelicGaloisAction.ExistsEvalEqIffExistsEqMulSelfTheory.ev u' (P ^ k)
    rw [(minpoly.dvd_iff.1 d :), Matrix.map_zero _ Rat.cast_zero, zero_mulVec, map_pow] at e1
    simp only [Matrix.map_zero _ Rat.cast_zero, zero_mulVec]
    rw [AdelicGaloisAction.ExistsEvalEqIffExistsEqMulSelfTheory.ev u' P]
    exact smul_eq_zero.2 ((smul_eq_zero.1 e1.symm).imp_left eq_zero_of_pow_eq_zero))
  refine End.isSemisimple_of_squarefree_aeval_eq_zero (p := P.map (algebraMap ℚ K))
    (PerfectField.separable_iff_squarefree.2 s).map.squarefree ?_
  rw [aeval_algHom_apply, aeval_map_algebraMap, mvPolynomialIdentity_24]
  have := aeval_algHom_apply (Algebra.ofId ℚ K).mapMatrix (ad D.L ℚ t) P
  rw [e, map_zero] at this
  exact (congrArg _ this).trans (map_zero _)
theorem isSemisimple_2 {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E] {S : Set (End K E)} (s : ∀ f ∈ S, f.IsSemisimple)
    (c : ∀ f ∈ S, ∀ g ∈ S, Commute f g) {f : End K E} (m : f ∈ Submodule.span K S) : f.IsSemisimple := by
  have c1 : ∀ f ∈ Submodule.span K S, ∀ g ∈ Submodule.span K S, Commute f g := fun f u g v =>
    Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight K g) (LinearMap.mulLeft K g)) |>.2 (fun f u =>
      Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulLeft K f) (LinearMap.mulRight K f)) |>.2 (c f u) v) u
  induction m using Submodule.span_induction with
  | mem f m => exact s f m
  | zero => exact End.isSemisimple_zero
  | add a b u v p q => exact p.add_of_commute (c1 a u b v) q
  | smul t a _ p => exact End.IsSemisimple_smul t p
theorem minpolySeparable_6 {D : Dt} {x : MatrixMvPolynomialCondition D.n ℝ} {𝔱 : CoeffConstantZeroCondition D.n} (p : D.IntegralIdentityLogCondition 𝔱 x) (c : D.cenImpl 𝔱 = 𝔱) {W : FlipCondition D.n K} (w : Lie.IsUnitCondition D.L W)
    {a : MatrixMvPolynomialCondition D.n K} (m : W⁻¹ *ᵥ a ∈ Submodule.span K (subIffIdeal K '' (𝔱 : Set _))) : (minpoly K (ad D.L K a)).Separable := by
  have i := mul_nonsing_inv W ((isUnit_iff_isUnit_det W).1 w.1)
  have s : End.IsSemisimple (toLinAlgEquiv' (ad D.L K (W⁻¹ *ᵥ a))) := by
    generalize W⁻¹ *ᵥ a = b at m
    have := Submodule.apply_mem_span_image_of_mem_span ((toLinAlgEquiv' : FlipCondition D.n K ≃ₐ[K] _).toLinearMap ∘ₗ matrixInProof_14 D.L K) m
    refine isSemisimple_2 ?_ ?_ this
    · rintro _ ⟨_, ⟨t, u, rfl⟩, rfl⟩
      exact endIsSemisimple_8 (connectedComponentIn_subset _ _ p.1) (submoduleIff_4.1 (c.symm ▸ submoduleMembership u : isAdicCompleteIdeal t ∈ submoduleInProof_2 (D.cenImpl 𝔱)) x p.2.2)
    · rintro _ ⟨_, ⟨t, u, rfl⟩, rfl⟩ _ ⟨_, ⟨t', u', rfl⟩, rfl⟩
      have : Commute (ad D.L K (subIffIdeal K t)) (ad D.L K (subIffIdeal K t')) := sub_eq_zero.1 (by
        rw [← mulIdentity_3, mvPolynomialIdentity_24, mvPolynomialIdentity_22, cenIff.1 (c.ge u') t u, mvPolynomialIdentity_24, valueEqZero, mvPolynomialEqZero_4])
      exact this.map (toLinAlgEquiv' : FlipCondition D.n K ≃ₐ[K] _)
  have e := s.minpoly_squarefree
  rw [minpoly.algEquiv_eq] at e
  refine (PerfectField.separable_iff_squarefree.2 e).of_dvd (minpoly.dvd _ _ ?_)
  have : ad D.L K a = MulSemiringAction.toAlgHom K _ (ConjAct.toConjAct w.1.unit) (ad D.L K (W⁻¹ *ᵥ a)) := by
    rw [MulSemiringAction.toAlgHom_apply, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, coe_units_inv, IsUnit.unit_spec,
      ← MvPolynomialIsHomogeneousCondition.singleIdentity_3 w.2 i, mulVec_mulVec, i, one_mulVec]
  rw [this, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
end PureShimura.E7
