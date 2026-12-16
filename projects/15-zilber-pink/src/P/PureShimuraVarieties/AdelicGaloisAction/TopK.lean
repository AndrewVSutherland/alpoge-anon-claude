import P.PureShimuraVarieties.AdelicGaloisAction.InclTop
import P.IntegralShimuraModels.AutomorphicGradedModel.DynamicalSetting
import P.PureShimuraVarieties.AdelicGaloisAction.DiagonalConstMulVecMemRootSetOfNe
import P.MumfordTateHeights.SymplecticBlockEmbeddings.DiagonalConstMulVecTraceEqSumRootsCharpoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.HeckeFrobenius.ProdInductionNonemptyIsAlgebraicTheory
open Matrix PureShimura.LT PureShimura.LT.A PureShimura.L Complex Submodule PureShimura.matrixInProof_3.TopAdjoinIUnionTheory
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv DimFinrankCondition ValuationPrimesFinrankCondition ContainsSpecialLinearImpl)

section
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V] (β : Module.Basis I ℂ V) {f : V →ₗ[ℂ] V} {χ : I → ℂ} {y : V} {j : I}
theorem co (h : ∀ k, f (β k) = χ k • β k) (y : V) (k : I) : β.repr (f y) k = χ k * β.repr y k := by
  classical
  exact LinearMap.congr_fun (β.ext (f₁ := β.coord k ∘ₗ f) (f₂ := χ k • β.coord k) fun i => by
    by_cases d : i = k <;> simp [h, d]) y
theorem addIdentity_11 (h : ∀ k, f (β k) = χ k • β k) {l : ℂ} (e : f y = l • y) (d : β.repr y j ≠ 0) : χ j = l :=
  mul_right_cancel₀ d (by rw [← co β h, e]; simp)
theorem comapEqValuation {N : Submodule ℂ V} (h : ∀ k, k ≠ j → ∃ (f : V →ₗ[ℂ] V) (χ : I → ℂ), (∀ k, f (β k) = χ k • β k) ∧ χ j ≠ χ k ∧ ∀ y ∈ N, f y ∈ N)
    (m : y ∈ N) (d : β.repr y j ≠ 0) : β j ∈ N := by
  classical
  obtain ⟨y, m, d, e⟩ : ∃ y ∈ N, β.repr y j ≠ 0 ∧ ∀ k ∈ Finset.univ.erase j, k ≠ j → β.repr y k = 0 := by
    induction Finset.univ.erase j using Finset.induction with
    | empty => exact ⟨y, m, d, nofun⟩
    | insert i s _ ih =>
      obtain ⟨y, m, d, e⟩ := ih
      obtain rfl | z := eq_or_ne i j
      · exact ⟨y, m, d, (Finset.forall_mem_insert _ _ _).2 ⟨fun a => (a rfl).elim, e⟩⟩
      obtain ⟨f, χ, a, b, c⟩ := h i z
      have t : ∀ k, β.repr (f y - χ i • y) k = (χ k - χ i) * β.repr y k := fun k => by simp [co β a, sub_mul]
      exact ⟨_, sub_mem (c y m) (smul_mem _ (χ i) m), t j ▸ mul_ne_zero (sub_ne_zero.2 b) d, (Finset.forall_mem_insert _ _ _).2
        ⟨fun _ => by rw [t, sub_self, zero_mul], fun k u w => by rw [t, e k u w, mul_zero]⟩⟩
  rw [← β.sum_repr y, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ z => by
    rw [e k (by simp [z]) z, zero_smul]] at m
  exact (smul_mem_iff _ d).1 m
end
variable {D : Dt} {c : MatrixMvPolynomialCondition D.n ℝ} {𝔱 : CoeffConstantZeroCondition D.n} {x : MatrixMvPolynomialCondition D.n ℂ}
section
variable (h : D.IntegralIdentityLogCondition 𝔱 c) (a : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0)
include a
theorem integralBoundEqZero_2 {y} (u : x ∈ integralBound 𝔱) (w : y ∈ integralBound 𝔱) : B D.L x y = 0 := valueEqZero_49 (V := ⊥) (fun u d w e => by
  rw [← mulVecDotProductEq_4, (a u).1 d w e]; exact funext fun _ => Rat.cast_zero) u w
theorem xMemIntegralBound_2 (k : ∀ t ∈ 𝔱, B D.L (A.idealEqFinrank t) x = 0) : x ∈ integralBound 𝔱 := toCMemIntegralBound.2 fun φ => (a _).2 fun t u => by
  rw [mulVecDotProductEq, ← algebraMapIdentity_49, ← algebraMapIdentity_14, show ad D.L ℂ (linearMapCompLeft _ t) *ᵥ x = 0 from k t u, neg_eq_zero]; exact funext fun _ => φ.map_zero
include h
open LieAlgebra in
theorem wbImpl : ∃ (I : Type) (_ : Fintype I) (β : Module.Basis I ℂ (MatrixMvPolynomialCondition D.n ℂ)) (χ : integralBound 𝔱 → I → ℂ), (∀ t k, B D.L t.1 (β k) = χ t k • β k) ∧
    ∀ j, β j ∈ integralBound 𝔱 ∨ ∀ k, k ≠ j → ∃ t, χ t j ≠ χ t k := by
  classical
  letI := mulMemToSubmodule D.L ℂ
  letI := la D.L ℂ
  have := letIInProof_2 D.L ℂ D.mem
  let H : LieSubalgebra ℂ (MatrixMvPolynomialCondition D.n ℂ) := { integralBound 𝔱 with lie_mem' := fun u w => (congrArg (· ∈ integralBound 𝔱) (integralBoundEqZero_2 a u w)).mpr (zero_mem _) }
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (integralBoundEqZero_2 a x.2 y.2)⟩
  have : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => xMemIntegralBound_2 a fun t u =>
    (equivPerm_3 (l := 0) (t := isAdicCompleteIdeal t) (connectedComponentIn_subset _ _ h.1) (injectiveComapIdentity ((comapIdentityIdentity_3 _ _).trans ((integralBoundEqZero_2 a (comapIdentityIffSubmodule.2 h.2.2)
      (integralBoundIff.2 u)).trans (funext fun _ => rfl))))).2 (integralBoundEqZero_2 a (integralBoundIff.2 u) ((H.mem_normalizer_iff' y).1 m _ (integralBoundIff.2 u))))
    H.le_normalizer⟩
  have : IsAddTorsionFree (MatrixMvPolynomialCondition D.n ℂ) := .of_isTorsionFree ℂ _
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (Basis ι H) :=
    ⟨_, inferInstance, (exists_basis_of_base (IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  obtain ⟨I, _, β, w, hw⟩ := existsBasisSubmodule b
  refine ⟨I, inferInstance, β, fun t k => ∑ i, w k i * b.baseSupp i t, hw.mulEqDiagonal_2, fun j => (em (w j = 0)).imp (hw.tor j) fun z k d => ?_⟩
  obtain ⟨i, e⟩ := Function.ne_iff.1 fun e => d (hw.inj j k e z).symm
  obtain ⟨t, u⟩ := baseSuppIdentity_2 b (Pi.single i 1)
  exact ⟨t, by simpa [u, Pi.single_apply] using e⟩
end
theorem pderivGt : matrixInProof_72 := fun D c 𝔱 ⟨h, a, _⟩ => by
  obtain ⟨I, _, β, χ, e, s⟩ := wbImpl h a
  have m : D.subDep c ≤ 𝔱 := sInf_le h.2
  have y := comapIdentityIffSubmodule.2 h.2.2
  refine ⟨⟨h.1, span_eq_bot.2 (by rintro _ ⟨u, d, w, f, rfl⟩; exact (a u).1 (m d) w (m f))⟩, ?_, ?_⟩
  · suffices k : ∀ U U', ValuationPrimesFinrankCondition c 𝔱 U → ValuationPrimesFinrankCondition c 𝔱 U' → {j | β j ∈ integralBound U} = {j | β j ∈ integralBound U'} → U ≤ U' from
      Set.Finite.of_finite_image (f := fun U => {j | β j ∈ integralBound U}) (Set.toFinite _) fun U u U' u' q =>
        (k U U' u u' q).antisymm (k U' U u' u q.symm)
    refine fun U U' u u' q => u.1.2 U' u'.1.1.2.1 fun w b => ?_
    rw [← neg_mem_iff, ← mulVecLinApplyMulVecMulVecEq h.1 b.2, ← comapIdentityIffSubmodule, comapIdentityIdentity_3]
    refine mem_comap.1 (coeffMemE β fun j d => mem_comap.2 ((s j).elim (fun z => integralBoundEqZero_2 a y z ▸ zero_mem _) fun z => ?_))
    exact e ⟨_, y⟩ j ▸ smul_mem _ _ (q.le (comapEqValuation β (fun k f => (z k f).elim fun t g => ⟨_, _, e t, g, fun _ => valueEqZero_49
      (fun r r' w w' => mulVecDotProductEq_4 (L := D.L) r w ▸ integralBoundIff.2 (u.2.1 r r' w w')) t.2⟩) (comapIdentityIffSubmodule.2 (wMembership u.1.1.2.2 w b.1)) d))
  obtain ⟨f, f1, f2, f3Impl⟩ := exists_fun_fin_finrank_span_eq ℂ {z : MatrixMvPolynomialCondition D.n ℂ | (∀ j, IsAlgebraic ℚ (z j)) ∧
    (∀ h ∈ integralBound 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ z = l • z) ∧ ∀ g : FlipCondition D.n ℂ, MvPolynomialIsHomogeneousCondition D.L g → (∀ h ∈ integralBound 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ z = l • z}
  generalize hG : {z : MatrixMvPolynomialCondition D.n ℂ | _} = G at f f1 f2 f3Impl
  have t : ⊤ ≤ span ℂ G := fun y _ => coeffMemE β fun j _ => (s j).elim (fun z => integralBoundLeLinearMap.2 (fun u d => subset_span (hG.le
    ⟨fun _ => isAlgebraic_rat ℚ _, fun t b => ⟨0, (integralBoundEqZero_2 a b (integralBoundIff.2 d)).trans (zero_smul _ _).symm⟩,
      fun g _ b => ⟨1, (b _ (integralBoundIff.2 d)).trans (one_smul _ _).symm⟩⟩)) z) fun z => by
    have l : ∀ y, (∀ t : integralBound 𝔱, B D.L t.1 y = χ t j • y) → ∃ r : ℂ, r • β j = y := fun y b => mem_span_singleton.1
      (coeffMemE β fun k d => by_contra fun q => (z k fun o => q (o ▸ mem_span_singleton_self _)).elim fun t g =>
        g (addIdentity_11 β (e t) (b t) d).symm)
    obtain ⟨y, y0Impl, y1Impl, y2⟩ := bindEqAdd (E := algebraicClosure ℚ ℂ) (β.ne_zero j)
    obtain ⟨r, rfl⟩ := l y fun t => by
      have := integralBoundLeLinearMap (V := LinearMap.eqLocus ((B D.L).flip y) ((β.coord j ∘ₗ (B D.L).flip (β j)).smulRight y)).2 (fun u d => by
        have o := e ⟨_, integralBoundIff.2 d⟩ j
        have := y2 (ad D.L ℂ (A.idealEqFinrank u) - χ ⟨_, integralBoundIff.2 d⟩ j • 1) (fun i k => sub_mem (eMembership_4 (fun _ => SubfieldClass.ratCast_mem _ _) i k)
          (mul_mem (mem_algebraicClosure_iff.2 ⟨_, (charpoly_monic _).ne_zero, (ev u).2 ⟨_, β.ne_zero j, o⟩⟩) (by
            by_cases q : i = k <;> simp [one_apply, q]))) (by rw [sub_mulVec, smul_mulVec, one_mulVec]; exact sub_eq_zero.2 o)
        rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, ← fderivIdentityEvalEq] at this
        simpa [show B D.L (A.idealEqFinrank u) (β j) = _ from o] using this) t.2
      simpa [e] using this
    refine (smul_mem_iff _ (left_ne_zero_of_smul y0Impl)).1 (subset_span (hG.le ⟨fun k => mem_algebraicClosure_iff.1 (y1Impl k), fun t b =>
      ⟨_, by rw [mulVec_smul, ← fderivIdentityEvalEq, e ⟨t, b⟩, smul_comm]⟩, fun g g1 g2 => (l (g *ᵥ β j) fun t => ?_).imp fun q o => by
        rw [mulVec_smul, ← o, smul_comm]⟩))
    rw [← mulVec_smul, ← e, fderivIdentityEvalEq, fderivIdentityEvalEq, g1.colIdentity, g2 _ t.2]
  subst hG
  refine ⟨(Module.Basis.mk f3Impl (t.trans f2.ge)).reindex (finCongr (by rw [eq_top_iff.2 t, finrank_top, Module.finrank_fin_fun])),
    fun i => ?_, fun i => ?_⟩ <;> rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exacts [(f1 _).1, (f1 _).2]

variable {α β : FlipCondition D.n ℚ} {d d' p m : ℕ}
theorem isIntegralIffPolynomial {n : ℕ} {A : FlipCondition n ℚ} : (∀ i j, (d * A i j).den = 1) ↔ ∃ B : FlipCondition n ℤ, B.map (Int.castRingHom ℚ) = (d : ℚ) • A :=
  ⟨fun h => ⟨of fun i j => (d * A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨B, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast _)⟩
theorem integrableGtMeasure (h : ∀ i j, (d * α i j).den = 1) (h' : ∀ i j, (d' * β i j).den = 1) : ∀ i j, ((d * d' : ℕ) * (α * β) i j).den = 1 :=
  let ⟨a, e⟩ := isIntegralIffPolynomial.1 h; let ⟨b, e'⟩ := isIntegralIffPolynomial.1 h'
  isIntegralIffPolynomial.2 ⟨a * b, by rw [Matrix.map_mul, e, e', smul_mul_smul_comm, Nat.cast_mul]⟩
theorem mulEqAntidiagonal (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) := ⟨MvPolynomialIsHomogeneousCondition.mul h.1 h'.1, fun y a => by
  change matrixInProof_4 (α * β) *ᵥ y ∈ _
  rw [mulIdentity_4, ← mulVec_mulVec]
  exact h.2 _ (h'.2 y a)⟩
theorem mulApplyOfRealAdd (h : DenEqvCondition D D d α) (h' : DenEqvCondition D D d' β) : DenEqvCondition D D (d * d') (α * β) :=
  let ⟨a, b, γ, e, f, g, i⟩ := h; let ⟨a', b', γ', e', f', g', i'⟩ := h'
  ⟨mul_pos a a', mulEqAntidiagonal b b', γ' * γ, mulEqAntidiagonal e' e, by rw [mul_assoc, ← mul_assoc γ, f, one_mul, f'],
    by rw [mul_assoc, ← mul_assoc β, g', one_mul, g], fun k l => ⟨integrableGtMeasure (fun k l => (i k l).1) (fun k l => (i' k l).1) k l,
      mul_comm d' d ▸ integrableGtMeasure (fun k l => (i' l k).2) (fun k l => (i l k).2) l k⟩⟩
theorem eqvInProof_19 (h : Eqv p m α 1) (h' : Eqv p m β 1) : Eqv p m (α * β) 1 := by
  obtain ⟨⟨k, A, e⟩, k', A', e'⟩ := And.intro h h'
  refine ⟨k + k', (p : ℤ) ^ k' • A + (p : ℤ) ^ k • A' + (m : ℤ) • (A * A'), ?_⟩
  have : matrixInProof_3.isAlgebraicIff ((p : ℤ) ^ k' • A + (p : ℤ) ^ k • A' + (m : ℤ) • (A * A')) =
      (p : ℚ) ^ k' • matrixInProof_3.isAlgebraicIff A + (p : ℚ) ^ k • matrixInProof_3.isAlgebraicIff A' + (m : ℚ) • (matrixInProof_3.isAlgebraicIff A * matrixInProof_3.isAlgebraicIff A') := by
    ext i j
    simp only [map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_apply]; push_cast; rfl
  rw [this, smul_add, smul_add, smul_smul (m : ℚ) m, ← smul_mul_smul_comm, smul_comm (m : ℚ), smul_comm (m : ℚ), ← e, ← e',
    smul_mul_smul_comm, smul_smul, smul_smul, mul_comm (_ ^ k'), ← pow_add, ← smul_add, ← smul_add]
  congr 1; noncomm_ring
theorem small (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (v : valuationSubringInProof p) (pp : p.Prime) {k : ℕ} {A : FlipCondition D.n ℤ} (e : matrixInProof_3.isAlgebraicIff A = (p : ℚ) ^ k • α)
    (h : ∀ b, IdealMvPolynomialCondition_12.subringInProof_10 (matrixInProof_3.idealEqFinrank α) b → b ∈ v.V ∧ ‖b‖ < 1) {b} (o : IdealMvPolynomialCondition_12.subringInProof_10 (matrixInProof_3.idealEqFinrank α) b) : b = 0 := by_contra fun z => by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℂ, ∀ a, a ∈ T ↔ a ≠ 0 ∧ IdealMvPolynomialCondition_12.subringInProof_10 (matrixInProof_3.idealEqFinrank α) a :=
    ⟨((minpoly ℚ α).rootSet_finite ℂ).toFinset.erase 0, fun _ => by simp [IdealMvPolynomialCondition_12.iffMinpolyRootSet]⟩
  have w : ∀ σ : LT.A.valuationSubringArithmeticAction, ∀ a ∈ T, σ a ∈ T := fun σ a m => let ⟨a0, y, y0Impl, u⟩ := (hT a).1 m
    (hT _).2 ⟨(map_ne_zero σ).2 a0, S σ y, valueNeZero_22 y0Impl, (Top.U.mvPolynomialPolynomial_3 σ y).symm.trans ((congrArg (S σ) u).trans (mapMulMulVecEq _ _ _))⟩
  obtain ⟨q, hq⟩ := aIdentity_6 a2 (c := ∏ a ∈ T, a) fun σ => (map_prod σ _ _).trans (Finset.prod_equiv σ.toEquiv
    (fun a => ⟨w σ a, fun m => σ.symm_apply_apply a ▸ w σ.symm _ m⟩) fun _ _ => rfl)
  have d := IdealMvPolynomialCondition_12.factorialMemSubring (q := p) (hq ▸ prod_mem fun a m => let ⟨_, y, y0Impl, u⟩ := (hT a).1 m
    ⟨k, IdealMvPolynomialCondition_12.polynomialEqEval_3 (A := A) ⟨y, y0Impl, by
      rw [mul_smul, ← u, ← smul_mulVec]
      exact congrArg (· *ᵥ y) (Matrix.ext fun i j => by simpa using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j))⟩⟩)
    (pp.coprime_iff_not_dvd.2 fun ⟨s, u⟩ => pp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes q.reduced (Int.natCast_dvd.1
      (IdealMvPolynomialCondition_12.valuationEqOne v.V pp v.lt (by
        rw [show (q.num : ℂ) = p * (s * q) by rw [← mul_assoc, ← Nat.cast_mul, ← u]; exact_mod_cast q.den_mul_eq_num.symm, map_mul]
        exact (mul_le_of_le_one_right' ((v.V.valuation_le_one_iff _).2 (mul_mem (natCast_mem _ s)
          (hq ▸ prod_mem fun a m => (h a ((hT a).1 m).2).1)))).trans_lt v.lt))) ⟨s, u⟩)).symm
  rw [← Rat.coe_int_num_of_den_eq_one d, Rat.cast_intCast] at hq
  have := Finset.prod_induction_nonempty (fun a => a) (‖·‖ < 1) (fun a a' u u' => (norm_mul a a').trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg a) u u'.le)) ⟨b, (hT b).2 ⟨z, o⟩⟩ fun a m => (h a ((hT a).1 m).2).2
  rw [← hq, norm_intCast] at this
  exact Finset.prod_ne_zero_iff.2 (fun a m => ((hT a).1 m).1)
    (hq.symm.trans (Int.cast_eq_zero.2 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))))
theorem mvPolynomialIdentity (h : c ∈ D.X) (g : MvPolynomialIsHomogeneousCondition D.L α) (i : α * β = 1) {l s : ℂ} (x0 : x ≠ 0) (e : matrixInProof_3.idealEqFinrank α *ᵥ x = l • x)
    (f : B D.L (comapIdentity c) x = s • x) : ‖l‖ = 1 := by_contra fun z => by
  have k : ∀ (y : MatrixMvPolynomialCondition D.n ℂ) (l' : ℂ), matrixInProof_3.idealEqFinrank α *ᵥ y = l' • y → ‖l'‖ = ‖l‖ → x ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ y = 0 := fun y l' e' q => by_contra fun d => by
    have := congrArg (fun M => x ⬝ᵥ M *ᵥ y) (MvPolynomialIsHomogeneousCondition.isKillingDistinct (g := matrixInProof_3.idealEqFinrank α) (g' := matrixInProof_3.idealEqFinrank β) (Top.U.SubalgebraMatrixCondition_2.ofRealIdentity_3 ℂ g)
      ((Top.U.mvPolynomialIdentity_15 _ _).symm.trans (i ▸ Top.U.mvPolynomialEqOne)))
    simp only [← mulVec_mulVec] at this
    rw [dotProduct_mulVec x, vecMul_transpose, e, e', mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
      mul_eq_right₀ d] at this
    have := congrArg norm this
    rw [norm_mul, q, norm_one] at this
    exact z (by nlinarith [norm_nonneg l])
  have a : x ∈ span ℂ {x, S A.cjImpl x} ∧ S A.cjImpl x ∈ span ℂ {x, S A.cjImpl x} := ⟨subset_span (.inl rfl), subset_span (.inr rfl)⟩
  refine x0 (mulEqZero (L := D.L) (J := c) (W := span ℂ {x, S A.cjImpl x}) (connectedComponentIn_subset _ _ h) (fun w b => ?_) (fun w b => ?_)
    x a.1 fun w b => ?_) <;> obtain ⟨r, r', rfl⟩ := mem_span_pair.1 b
  · rw [map_add, mapMulMulVecEq, mapMulMulVecEq, xIdentity_31]
    exact add_mem (smul_mem _ _ a.2) (smul_mem _ _ a.1)
  · rw [map_add, map_smul, map_smul, f, ← comapIdentityIdentity_9, ← mulVecDotProductEq_2, f, mapMulMulVecEq]
    exact add_mem (smul_mem _ _ (smul_mem _ _ a.1)) (smul_mem _ _ (smul_mem _ _ a.2))
  · rw [mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, k x l e rfl, k (S A.cjImpl x) _
      ((Top.U.mvPolynomialPolynomial_3 A.cjImpl x).symm.trans ((congrArg (S A.cjImpl) e).trans (mapMulMulVecEq _ _ _))) (norm_star l), smul_zero, smul_zero, add_zero]
theorem pderivGtSpan (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) : ContainsSpecialLinearComapIdentity := fun D c 𝔱 b => by
  obtain ⟨-, -, e, -, he⟩ := pderivGt D c 𝔱 b
  have le : span ℂ (comapIdentity '' (submoduleInProof_2 𝔱 : Set (MatrixMvPolynomialCondition D.n ℝ))) ≤ integralBound 𝔱 := span_le.2 (Set.image_subset_iff.2 fun _ => comapIdentityIffSubmodule.2)
  refine ⟨⟨smul_mem _ _ (subset_span ⟨c, b.1.2.2, rfl⟩), fun x l x0 q => ?_⟩, fun p v m h h' δ δ' pp p3Impl c1 c2 t t' => ?_⟩
  · rw [matrixMapSmulEq, smul_mulVec, ← eq_inv_smul_iff₀ I_ne_zero, smul_smul] at q
    obtain ⟨k, -, u⟩ := mulEqDiagonal_2 (connectedComponentIn_subset _ _ b.1.1) x0 q
    exact ⟨-k, by rw [inv_mul_eq_iff_eq_mul₀ I_ne_zero, ← mul_assoc, I_mul_I] at u; simp [u]⟩
  have k : ∀ {h δ}, Cc 𝔱 h → DimFinrankCondition v 𝔱 m h δ → ∃ (κ : _ → ℤ) (l : _ → ℂ), (∀ i, ad D.L ℂ h *ᵥ e i = (κ i : ℂ) • e i) ∧
      (∀ i, matrixInProof_3.idealEqFinrank δ *ᵥ e i = l i • e i) ∧ ∀ i, v.V.valuation (l i) = v.V.valuation p ^ κ i := fun {h δ} c1 t => by
    choose s hs using fun i => (he i).1 h (le c1.1)
    choose κ hκ using fun i => c1.2 _ _ (e.ne_zero i) (hs i)
    choose l hl using fun i => (he i).2 (matrixInProof_3.idealEqFinrank δ) (Top.U.SubalgebraMatrixCondition_2.ofRealIdentity_3 ℂ t.1.choose_spec.2.1.1) fun w u =>
      integralBoundLeLinearMap (V := LinearMap.eqLocus (matrixInProof_3.idealEqFinrank δ).mulVecLin .id).2 (fun a o => (Top.U.mvPolynomialIdentity_22 δ a).trans (congrArg _ (t.2.1 a o))) u
    exact ⟨κ, l, fun i => hκ i ▸ hs i, hl, fun i => t.2.2.2 _ _ _ (e.ne_zero i) (hκ i ▸ hs i) (hl i)⟩
  obtain ⟨⟨κ, l, k1Impl, k2Impl, k3⟩, κ', l', k1', matrixIdentity_41, hK1InProof_5⟩ := And.intro (k c1 t) (k c2 t')
  have p0 : v.V.valuation p ≠ 0 := (map_ne_zero _).2 (Nat.cast_ne_zero.2 pp.ne_zero)
  have ex : ∀ x : MatrixMvPolynomialCondition D.n ℂ, x ≠ 0 → ∃ i, e.repr x i ≠ 0 := fun x x0 => Finsupp.ne_iff.1 (e.repr.map_ne_zero_iff.2 x0)
  obtain ⟨⟨⟨j, t1⟩, t2, t3Impl, -⟩, ⟨j', hBLeMax⟩, hCLeMax, hDLeMax, -⟩ := And.intro t t'
  refine ⟨⟨⟨j + j', pow_add p j j' ▸ mulApplyOfRealAdd t1 hBLeMax⟩, fun a o => by rw [← mulVec_mulVec, hCLeMax a o, t2 a o], eqvInProof_19 t3Impl hDLeMax,
    fun x r s x0 q q' => ?_⟩, ?_⟩
  · obtain ⟨i, d⟩ := ex x x0
    have a1 := addIdentity_11 e (f := (ad D.L ℂ (h + h')).mulVecLin) (χ := fun i => (κ i + κ' i : ℤ)) (fun i => by
      rw [mulVecLin_apply, addIdentity_2, add_mulVec, k1Impl, k1', Int.cast_add, add_smul]) q d
    have a2 := addIdentity_11 e (f := (matrixInProof_3.idealEqFinrank (δ * δ')).mulVecLin) (χ := fun i => l' i * l i) (fun i => by
      rw [mulVecLin_apply, show matrixInProof_3.idealEqFinrank (δ * δ') = matrixInProof_3.idealEqFinrank δ * matrixInProof_3.idealEqFinrank δ' from Top.U.mvPolynomialIdentity_15 _ _, ← mulVec_mulVec, matrixIdentity_41, mulVec_smul, k2Impl,
        smul_smul]) q' d
    rw [← a2, ← Int.cast_injective a1, map_mul, k3, hK1InProof_5, zpow_add₀ p0, mul_comm]
  rintro ⟨m, rfl⟩ rfl
  obtain rfl : κ = κ' := funext fun i => Int.cast_injective (smul_left_injective ℂ (e.ne_zero i) ((k1Impl i).symm.trans (k1' i)))
  choose s hs using fun i => (he i).1 _ (comapIdentityIffSubmodule.2 b.1.2.2)
  obtain ⟨⟨-, g, β, -, i1Impl, i2Impl, i3Impl⟩, -, g', β', -, -, hIntegrableOnEqBy_4, -⟩ := And.intro t1 hBLeMax
  have u := fun i => mvPolynomialIdentity b.1.1 g.1 i2Impl (e.ne_zero i) (k2Impl i) (hs i)
  have u' := fun i => mvPolynomialIdentity b.1.1 g'.1 hIntegrableOnEqBy_4 (e.ne_zero i) (matrixIdentity_41 i) (hs i)
  have analyticAtInProof : ∀ i, l i ≠ 0 := fun i => norm_ne_zero_iff.1 ((u i).trans_ne one_ne_zero)
  have q : ∀ i, matrixInProof_3.idealEqFinrank ((3 : ℚ)⁻¹ • (β * (δ' - δ))) *ᵥ e i = ((3 : ℂ)⁻¹ * (l' i / l i - 1)) • e i := fun i => by
    have := congrArg (Top.U.mvPolynomialInProof_5 ℂ β *ᵥ ·) (show Top.U.mvPolynomialInProof_5 ℂ δ *ᵥ _ = _ from k2Impl i)
    simp only [mulVec_mulVec, ← Top.U.mvPolynomialIdentity_15, i1Impl, Top.U.mvPolynomialEqOne, one_mulVec, mulVec_smul] at this
    rw [show matrixInProof_3.idealEqFinrank ((3 : ℚ)⁻¹ • (β * (δ' - δ))) = (3 : ℂ)⁻¹ • (Top.U.mvPolynomialInProof_5 ℂ β * (matrixInProof_3.idealEqFinrank δ' - matrixInProof_3.idealEqFinrank δ)) from Matrix.ext fun i j => by
      simp [mul_apply, Top.U.mvPolynomialInProof_5], smul_mulVec, ← mulVec_mulVec, sub_mulVec, k2Impl, matrixIdentity_41, ← sub_smul, mulVec_smul,
      (eq_inv_smul_iff₀ (analyticAtInProof i)).2 this.symm, smul_smul, smul_smul, mul_assoc, ← div_eq_mul_inv, sub_div, div_self (analyticAtInProof i)]
  obtain ⟨⟨r, A, eA⟩, ⟨r', A', factorialBoundTransEq⟩, C, eCImpl⟩ := And.intro t3Impl (And.intro hDLeMax (isIntegralIffPolynomial.1 fun i j => (i3Impl j i).2))
  have z := fun i => small a2 v pp (k := j + (r + r')) (A := C * ((m : ℤ) • ((p : ℤ) ^ r • A' - (p : ℤ) ^ r' • A))) (by
    have : matrixInProof_3.isAlgebraicIff (C * ((m : ℤ) • ((p : ℤ) ^ r • A' - (p : ℤ) ^ r' • A))) = C.map (Int.castRingHom ℚ) *
        ((3 : ℚ)⁻¹ • ((p : ℚ) ^ r • ((3 * m : ℕ) : ℚ) • matrixInProof_3.isAlgebraicIff A' - (p : ℚ) ^ r' • ((3 * m : ℕ) : ℚ) • matrixInProof_3.isAlgebraicIff A)) := by
      refine (Matrix.map_mul (f := Int.castRingHom ℚ)).trans (congrArg _ (Matrix.ext fun i j => ?_))
      simp only [map_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, eq_intCast]; push_cast; ring
    rw [this, eCImpl, ← eA, ← factorialBoundTransEq, smul_smul, smul_smul, mul_comm (_ ^ r'), ← smul_sub, sub_sub_sub_cancel_right, smul_smul,
      smul_mul_smul_comm, smul_smul]
    congr 1; push_cast; ring) (fun a ⟨x, x0, o⟩ => by
      obtain ⟨i, d⟩ := ex x x0
      rw [← addIdentity_11 e (f := mulVecLin _) q o d]
      refine ⟨mul_mem ((v.V.valuation_le_one_iff _).1 ?_) (sub_mem ((v.V.valuation_le_one_iff _).1 ?_) (one_mem _)), ?_⟩
      · rw [map_inv₀]
        exact inv_le_one_of_one_le₀ (not_lt.1 fun w => p3Impl ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1
          (Int.natCast_dvd_natCast.1 (IdealMvPolynomialCondition_12.valuationEqOne v.V pp v.lt (by exact_mod_cast w)))))
      · rw [map_div₀, k3, hK1InProof_5, div_self (zpow_ne_zero _ p0)]
      · have := norm_sub_le (l' i / l i) 1
        rw [norm_div, u, u', norm_one] at this
        rw [norm_mul, norm_inv, Complex.norm_ofNat]; linarith) ⟨_, e.ne_zero i, q i⟩
  have : (matrixInProof_3.idealEqFinrank δ).mulVecLin = (matrixInProof_3.idealEqFinrank δ').mulVecLin := e.ext fun i => by
    rw [mulVecLin_apply, mulVecLin_apply, k2Impl, matrixIdentity_41, (div_eq_one_iff_eq (a := l' i) (analyticAtInProof i)).1 (by simpa [sub_eq_zero] using z i)]
  exact map_injective Rat.cast_injective (ext_iff_mulVec.2 (LinearMap.congr_fun this))
end PureShimura.HeckeFrobenius.ProdInductionNonemptyIsAlgebraicTheory
