import P.SpecialClosureComplexity.AuxiliaryModularForms.ProdEqZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix Complex PureShimura.L PureShimura.LT PureShimura.SpecialClosureComplexity PureShimura.E PureShimura.E.TraceCompCommExtIffMulVecTheory PureShimura.Top.U Module PureShimura.AdelicGaloisAction PureShimura.SpecialClosureComplexity.R
open InvariantKernel (matrixInProof_8)
open NormedSpace (exp)
section
variable {n : ℕ} {L : LieLattice n} {e A X : FlipCondition n ℂ} {W C : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)}
theorem existsEndEigenspace (a : ∀ v, A *ᵥ A *ᵥ A *ᵥ v = A *ᵥ v) (c : ∀ v, e *ᵥ A *ᵥ v = A *ᵥ e *ᵥ v) (k : ∀ v ∈ W, A *ᵥ v ∈ W)
    (p : ∀ v ∈ W, v - e *ᵥ v ∈ C) (q : ∀ b, ∃ v ∈ W, e *ᵥ v = e *ᵥ b) (d : finrank ℂ ↥(C ⊓ End.eigenspace A.mulVecLin 1) <
      finrank ℂ ↥(LinearMap.range e.mulVecLin ⊓ End.eigenspace A.mulVecLin 1)) : ∃ x ∈ W, e *ᵥ x = x ∧ x ≠ 0 := by
  have w : ∀ v, v ∈ End.eigenspace A.mulVecLin 1 ↔ A *ᵥ v = v := fun v => End.mem_eigenspace_iff.trans (by rw [one_smul, mulVecLin_apply])
  by_contra! z
  refine d.not_ge (((Submodule.finrank_mono (t := (W ⊓ End.eigenspace A.mulVecLin 1).map e.mulVecLin) ?_).trans
    (Submodule.finrank_map_le _ _)).trans (LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.id - e.mulVecLin).restrict
      fun v u => ⟨p v u.1, (w _).2 (show A *ᵥ (v - e *ᵥ v) = v - e *ᵥ v by rw [mulVec_sub, ← c, (w v).1 u.2])⟩)
      ((injective_iff_map_eq_zero _).2 fun v u => Subtype.ext (z v.1 v.2.1 (sub_eq_zero.1 (congrArg Subtype.val u)).symm))))
  rintro _ ⟨⟨b, rfl⟩, u⟩
  obtain ⟨v, m, r⟩ := q b
  refine ⟨(2 : ℂ)⁻¹ • (A *ᵥ A *ᵥ v + A *ᵥ v), Submodule.smul_mem _ _ ⟨add_mem (k _ (k v m)) (k v m), (w _).2 (by
    rw [mulVec_add, a, add_comm])⟩, ?_⟩
  have := (w _).1 u
  rw [mulVecLin_apply] at this
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_smul, mulVec_add, c, c, r, this, this, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]
theorem expIdentity_68 {B : FlipCondition n ℝ} (h : X * B.map ofReal = B.map ofReal * X) : X * (exp B).map ofReal = (exp B).map ofReal * X := by
  have q : ∀ φ : ℂ →ₗ[ℝ] ℝ, (X * (exp B).map ofReal).map φ = ((exp B).map ofReal * X).map φ := fun φ =>
    (algebraMapEqMul_3 φ X _).trans ((expIdentity_16 ((algebraMapEqMul_3 φ X B).symm.trans ((congrArg (·.map φ) h).trans (algebraMapEqMul_2 φ B X)))).trans (algebraMapEqMul_2 φ _ X).symm)
  exact Matrix.ext fun i j => Complex.ext (congrFun₂ (q reLm) i j) (congrFun₂ (q imLm) i j)
theorem existsMulIdentityMatrix {K : Type} [Field K] [CharZero K] (φ : K →ₗ[ℚ] ℚ) (a : MatrixMvPolynomialCondition n K) (t : MatrixMvPolynomialCondition n ℚ) :
    φ ∘ (ad L K (subIffIdeal K t) *ᵥ a) = ad L ℚ t *ᵥ (φ ∘ a) := by
  rw [mvPolynomialIdentity_24]
  exact castHomIdentity_2 φ _ a
theorem submoduleMembership_78 {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (f : K →+* K') {U : CoeffConstantZeroCondition n} {a : MatrixMvPolynomialCondition n K}
    (h : a ∈ Submodule.span K (subIffIdeal K '' (U : Set _))) : f ∘ a ∈ Submodule.span K' (subIffIdeal K' '' (U : Set _)) :=
  submoduleIff_3.2 fun ψ => submoduleIff_3.1 h (ψ ∘ₗ f.toRatAlgHom.toLinearMap)
theorem valueEqZero_1070 {K : Type} [Field K] [CharZero K] {M : FlipCondition n ℚ} {w : MatrixMvPolynomialCondition n K} (h : mvPolynomialInProof_5 K M *ᵥ w = 0) (φ : K →ₗ[ℚ] ℚ) : M *ᵥ (φ ∘ w) = 0 :=
  (castHomIdentity_2 φ M w).symm.trans ((congrArg (φ ∘ ·) h).trans (funext fun _ => φ.map_zero))
theorem ofRealRatCastPrimeEq (a : MatrixMvPolynomialCondition n ℚ) : linearMapCompLeft n a = subIffIdeal ℂ a := (comapIdentityIdentity_6 a).trans (funext fun _ => ofReal_ratCast _)
end
variable {l : ℕ} [Fact l.Prime] {S : EvenAevalIdentityValuationData} {D D₁ : Dt} {k : snocLast} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {g : FlipCondition D.n ℚ_[l]} {a : MatrixMvPolynomialCondition D.n ℚ_[l]}
  {e : FlipCondition D.n ℂ}
theorem submoduleMembership_173 (mvPolynomialIff : MulFinTwoEtaFinTwoTheory.TopPrimeCondition_2 S) (h : y ∈ D.X) (m : g ∈ subfieldOneMem l (S.C D) k y) {t} (v : t ∈ D.subDep y) :
    g *ᵥ subIffIdeal ℚ_[l] t ∈ Submodule.span ℚ_[l] (subIffIdeal ℚ_[l] '' (D.subDep y : Set _)) := by
  obtain ⟨A, A1, A2⟩ := mulMemLinearMap (D.subDep y)
  obtain ⟨d, B, -, d0, q, -⟩ := existsElimInl_2 (1 - A) (1 - A)
  obtain ⟨u, ⟨σ, -, p⟩, c⟩ := m
  have e0 : ∀ z, zeroLocusGt z ∈ D.subDep y → ∀ j i, ((l ^ j : ℕ) : ℤ) ∣ ((B * u (l ^ j)) *ᵥ z - (0 : FlipCondition D.n ℤ) *ᵥ z) i := fun z w j i => by
    obtain ⟨b, b1Impl, b2Impl⟩ := mvPolynomialIff D σ y u _ p (subDep_2 h) _ (mvPolynomialPolynomial (l := l) j) z w
    have r : B *ᵥ b = 0 := injectiveMatrix (by rw [castInProof, q, smul_mulVec, sub_mulVec, one_mulVec, A2 _ b1Impl, sub_self, smul_zero, aevalIff_16])
    rw [zero_mulVec, ← r, ← mulVec_mulVec, ← mulVec_sub]
    generalize u (l ^ j) *ᵥ z - b = x at b2Impl
    show _ ∣ ∑ i', B i i' * x i'
    exact Finset.dvd_sum fun i' _ => (b2Impl i').mul_left _
  have e1 : (isHomogeneousDvdCastRingHom l B * g) *ᵥ submoduleMatrixProjectiveVarieties t = isHomogeneousDvdCastRingHom l (0 : FlipCondition D.n ℤ) *ᵥ submoduleMatrixProjectiveVarieties t :=
    ExpCondition_3.on ((ExpCondition_3.const B).mul (show ExpCondition_3 (fun j => u (l ^ j)) g from c)) (ExpCondition_3.const (l := l) (0 : FlipCondition D.n ℤ)) e0 v
  have e2 : mvPolynomialInProof_5 ℚ_[l] ((d : ℚ) • (1 - A)) *ᵥ g *ᵥ subIffIdeal ℚ_[l] t = 0 := by
    rw [show isHomogeneousDvdCastRingHom l (0 : FlipCondition D.n ℤ) = 0 from Matrix.map_zero _ Int.cast_zero, zero_mulVec, ← mulVec_mulVec] at e1
    rw [← q, mvPolynomialCast]
    exact e1
  generalize g *ᵥ subIffIdeal ℚ_[l] t = w at e2
  refine submoduleIff_3.2 fun φ => ?_
  have e3Impl := valueEqZero_1070 e2 φ
  rw [smul_mulVec, sub_mulVec, one_mulVec] at e3Impl
  rw [sub_eq_zero.1 ((smul_eq_zero.1 e3Impl).resolve_left (Nat.cast_ne_zero.2 d0.ne'))]
  exact A1 _
theorem integralBoundMembership_10 (t1 : CoreConditionSpanInsertCondition) (mvPolynomialIff : MulFinTwoEtaFinTwoTheory.TopPrimeCondition_2 S) (h : y ∈ D.X) (m : g ∈ subfieldOneMem l (S.C D) k y) (s : submoduleInProof_23 D.L g a) (κ : ℚ_[l] →+* ℂ) :
    κ ∘ a ∈ integralBound (matrixInProof_96 D (D.subDep y) (D.subDep y) ⊓ D.cenImpl (D.cenImpl (D.subDep y))) := by
  have o : a ∈ inlEqMvPolynomial D.L (Submodule.span ℚ_[l] (subIffIdeal ℚ_[l] '' (D.subDep y : Set _))) := aMembership_29 s fun v u => by
    rw [← mulVecLin_apply, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ u
    rintro _ ⟨t, v, rfl⟩
    exact submoduleMembership_173 mvPolynomialIff h m v
  refine toCMemIntegralBound.2 (submoduleIff_3.1 (submoduleMembership_78 κ (submoduleIff_3.2 fun φ => Submodule.mem_inf.2
    ⟨submoduleIffMul.2 fun t v => ?_, cenIff.2 fun t v => ?_⟩)))
  · rw [mulVecDotProductEq, neg_mem_iff, ← existsMulIdentityMatrix, mulVecDotProductEq]
    exact submoduleIff_3.1 (neg_mem (E7.subDepIff.1 o _ (Submodule.subset_span ⟨t, v, rfl⟩))) φ
  · rw [← existsMulIdentityMatrix, mulVecDotProductEq, show ad D.L _ a *ᵥ subIffIdeal _ t = 0 from valueEqZero_136 s (expConditionConstEq t1 m (fun t v =>
      submoduleIff_4.1 (submoduleMembership v) y (subDep_2 h).2.2) v), neg_zero]
    exact funext fun _ => φ.map_zero
omit [Fact l.Prime] in
theorem matrixMembership_18 (h : D.SubSubmoduleCondition U y) : ∀ a ∈ matrixInProof_96 D U U ⊓ D.cenImpl (D.cenImpl U), ∀ b ∈ matrixInProof_96 D U U ⊓ D.cenImpl (D.cenImpl U), ad D.L ℚ a *ᵥ b ∈ aevalIdentity_2 D (D.aevalEqPolynomial U) :=
  fun a u b v => by
    obtain ⟨m, p, c, q, r⟩ := Submodule.mem_sup.1 (matrixLeCen h u.1)
    obtain ⟨m', p', c', q', rfl⟩ := Submodule.mem_sup.1 (matrixLeCen h v.1)
    rw [mulVec_add, mulVecDotProductEq a c', cenIff.1 u.2 c' q', neg_zero, add_zero, ← r, addIdentity_2, add_mulVec, mulVecDotProductEq c, cenIff.1 q m' p', neg_zero,
      add_zero]
    exact uLeAevalIdentity (Submodule.subset_span ⟨m, p, m', p', rfl⟩)
theorem submoduleSpanLeMem (tendstoGtAtTop_2 : ExpSymSubgroupCondition) {b : MatrixMvPolynomialCondition D.n (intermediateFieldInProof_12 l)} (H : ∀ A : FlipCondition D.n ℚ, (∀ a, A *ᵥ a ∈ U) → ∀ z ≠ 0,
    ZcImpl {X | ∃ g ∈ subfieldOneMem l (S.C D) k y, X = g.map (ackBound_6 l) * mvPolynomialInProof_5 _ A} (evalGtIdentity (ad D.L _ b) z * mvPolynomialInProof_5 _ A)) {v} (m : v ∈ prodEqZero l k y (S.C D))
    (m' : v ∈ Submodule.span (intermediateFieldInProof_12 l) (subIffIdeal _ '' (aevalIdentity_2 D U : Set _))) : ad D.L _ b *ᵥ v ∈ prodEqZero l k y (S.C D) := by
  obtain ⟨A, A1, A2⟩ := mulMemLinearMap U
  obtain ⟨f, q⟩ := (Submodule.span_le (p := fractionRingAlgebraMap D.L (mvPolynomialInProof_5 (intermediateFieldInProof_12 l) A))).2 (Set.image_subset_iff.2 fun t r => symplecticGroupMembership (by
    rintro _ ⟨ω, w, a, u, rfl⟩
    rw [← A2 a u, ← mvPolynomialIdentity_22, ← mvPolynomialIdentity_22]
    exact mulVecLinMulVecBilinMem (mvPolynomialMemProdGt (mvPolynomialIff_2.2 w)) _) t r) m'
  refine vMembership_16 (tendstoGtAtTop_53 _ tendstoGtCoeff tendstoGtAckBound) fun j => sub_mem ?_ m
  rw [← q _ fun X c => mulIdentity_469 (mvPolynomialIff_2.1 c b).symm, ← Submodule.mem_comap]
  refine (H A A1 _ (tendstoGtCoeff j).2).natDegreeNeEval ?_
  rintro _ ⟨g, u, rfl⟩
  rw [Submodule.mem_comap, q _ (coefficientNormIffAddSubgroup.1 (commuteMatrixMem (ackBound_6 l) (evalIff_10.1 (fderivExpCondition tendstoGtAtTop_2 u))))]
  exact ackBoundMembership_3 (lieSubMembership tendstoGtAtTop_2 u) v m
theorem gEqInl (s : SubringCoeffCondition D.L (integralBound (aevalIdentity_2 D U))) (h : subalgebraValuationSubring D.L (integralBound (aevalIdentity_2 D U)) e) {φ : submoduleInProof_31 D₁ D} (varLocalHeight : Top.U.SubalgebraMatrixCondition_2 D₁.L D.L φ)
    (coeffIffRange : LinearMap.range φ.mulVecLin = U) (κ : ℚ_[l] →+* ℂ) {P : MatrixMvPolynomialCondition D₁.n ℚ_[l] → Prop} {M : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ)}
    (H : ∀ V : adjoinFiniteDimensional D₁.n ℚ_[l], (∀ ω ∈ prodGt D₁.L ℚ, ∀ a, P a → mvPolynomialInProof_5 _ ω *ᵥ a ∈ V) → ∀ b, b ∈ V)
    (p : ∀ a, P a → e *ᵥ mvPolynomialInProof_5 ℂ φ *ᵥ (κ ∘ a) ∈ M) (b) : e *ᵥ b ∈ M := by
  have f1 : ∀ x, mvPolynomialInProof_5 ℂ φ *ᵥ x ∈ integralBound (aevalIdentity_2 D U) := yMemV (V := (integralBound (aevalIdentity_2 D U)).comap (mvPolynomialInProof_5 ℂ φ).mulVecLin) fun v => by
    rw [Submodule.mem_comap, mulVecLin_apply, mvPolynomialIdentity_22, ← ofRealRatCastPrimeEq]; exact R.qParamIff (uLeAevalIdentity (coeffIffRange.le ⟨v, rfl⟩))
  have f2 : ∀ b, ∃ x, e *ᵥ mvPolynomialInProof_5 ℂ φ *ᵥ x = e *ᵥ b := fun b => by
    obtain ⟨a, u, r⟩ := h.gEqInl s b
    obtain ⟨x, rfl⟩ := (integralBoundLeLinearMap (S := LinearMap.range (mvPolynomialInProof_5 ℂ φ).mulVecLin)).2 (fun a v => (coeffIffRange.ge v).elim fun x q =>
      ⟨subIffIdeal ℂ x, (mvPolynomialIdentity_22 φ x).trans ((congrArg _ q).trans (ofRealRatCastPrimeEq a).symm)⟩) u
    exact ⟨x, r⟩
  have f3Impl : ∀ x z, colIdentity D.L (e *ᵥ mvPolynomialInProof_5 ℂ φ *ᵥ x) (e *ᵥ mvPolynomialInProof_5 ℂ φ *ᵥ z) = e *ᵥ mvPolynomialInProof_5 ℂ φ *ᵥ ad D₁.L ℂ x *ᵥ z := fun x z => by
    rw [(varLocalHeight.ofRealIdentity_3 ℂ).colIdentity, h.hom s (s.sub _ (f1 x))]
  obtain ⟨x, r⟩ := f2 b
  refine r ▸ (vEqTop D₁.mem (V := M.comap (e.mulVecLin ∘ₗ (mvPolynomialInProof_5 ℂ φ).mulVecLin)) fun ε c i d x => ?_).ge (Submodule.mem_top (x := x))
  show e *ᵥ mvPolynomialInProof_5 ℂ φ *ᵥ ε *ᵥ x ∈ M
  by_cases z : e *ᵥ mvPolynomialInProof_5 ℂ φ *ᵥ ε *ᵥ x = 0
  · exact z ▸ zero_mem _
  have q : ∀ v, e *ᵥ mvPolynomialInProof_5 ℂ φ *ᵥ ε *ᵥ v = e *ᵥ mvPolynomialInProof_5 ℂ φ *ᵥ v := fun v => by
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
    refine h.xEqZero_6 s (h.eeImpl _) fun b u => ?_
    obtain ⟨w, r⟩ := h.min (LinearMap.range (e.mulVecLin ∘ₗ (mvPolynomialInProof_5 ℂ φ).mulVecLin ∘ₗ ε.mulVecLin)) (fun a u b ⟨w, r⟩ v => by
      obtain ⟨x, q⟩ := f2 a
      rw [h.arithmeticActionImpl s (s.sub a u) v, ← q, ← r]
      exact ⟨_, ((f3Impl _ _).trans (congrArg (e *ᵥ mvPolynomialInProof_5 ℂ φ *ᵥ ·) (polynomialIdentity_9 c x w).symm)).symm⟩) _ ⟨x, rfl⟩ (h.eeImpl _) z b
    rw [← u, ← r]
    refine (f3Impl _ _).trans ?_
    rw [mulVecLin_apply, mulVecMulVecPolynomialIdentityEq c, mulVec_sub, mulVec_mulVec v, i, sub_self, mulVec_zero, mulVec_zero, mulVec_zero]
  letI := κ.toAlgebra
  refine yMemV (V := M.comap (e.mulVecLin ∘ₗ (mvPolynomialInProof_5 ℂ φ).mulVecLin ∘ₗ ε.mulVecLin)) (fun v => mapRatCastCoeffIdentityEq κ v ▸ H (((M.comap (e.mulVecLin ∘ₗ
    (mvPolynomialInProof_5 ℂ φ).mulVecLin ∘ₗ ε.mulVecLin)).restrictScalars ℚ_[l]).comap ((Algebra.linearMap ℚ_[l] ℂ).compLeft _)) (fun ω w a u =>
      show e *ᵥ mvPolynomialInProof_5 ℂ φ *ᵥ ε *ᵥ (κ ∘ (mvPolynomialInProof_5 _ ω *ᵥ a)) ∈ M from ?_) _) x
  obtain ⟨t, r⟩ := mulIdentity_344 D₁.mem c i d (mvPolynomialMemProdGt w)
  rw [mapMatrixIdentity, mvPolynomialIdentity_44, mulVec_mulVec _ ε, r, smul_mulVec, mulVec_smul, mulVec_smul, q]
  exact M.smul_mem t (p a u)
end PureShimura.E7
