import P.PureShimuraVarieties.AdelicGaloisAction.ArithmeticAction
import P.PureShimuraVarieties.HermitianSymmetricDomains.ScalarColumnImage
import P.PureShimuraVarieties.GeneralPosition.UnivPiFinset
import P.PureShimuraVarieties.AdelicGaloisAction.DenMapMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.HasSubstOfConstantCoeffZeroLeOrderMul

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.R
open Matrix Module NumberField PureShimura.L PureShimura.AdelicGaloisAction PureShimura.E SiegelModularVarieties.IntegralClosureBounds
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction subringInProof MatrixTranslateIsSymmPhaseCases)
open scoped IntermediateField

abbrev matrixInProof_61 (k : snocLast) : Subgroup (ℂ ≃+* ℂ) := fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ)
theorem matrixIff_2 {k : snocLast} {σ : ℂ ≃+* ℂ} : σ ∈ matrixInProof_61 k ↔ ∀ a ∈ k, σ a = a := mem_fixingSubgroup_iff _
open Polynomial in
theorem gMemH (f1 : ThetaFunctions.hcoordEach) {k k₂ : snocLast} [FiniteDimensional ℚ k] [FiniteDimensional ℚ k₂] {H : Subgroup (matrixInProof_61 k)} (i : H.index ≠ 0)
    (h : ∀ g : matrixInProof_61 k, g.1 ∈ matrixInProof_61 k₂ → g ∈ H) : ∃ k' : snocLast, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      finrank ℚ k' ≤ finrank ℚ k * H.index ∧ ∀ g : matrixInProof_61 k, g.1 ∈ matrixInProof_61 k' → g ∈ H := by
  classical
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ k₂
  have h1 : ∀ g : matrixInProof_61 k, g.1 θ = θ → g ∈ H := fun g e => h g (matrixIff_2.2 fun a u => DFunLike.congr_fun
    ((Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ (fun _ => IsAlgClosed.splits _) θ).1 hθ
      (a₁ := g.1.toRingHom.toRatAlgHom.comp k₂.val) (a₂ := k₂.val) e) ⟨a, u⟩)
  obtain ⟨O, hO⟩ : ∃ O : Finset ℂ, ∀ z, z ∈ O ↔ ∃ g ∈ H, g.1 θ = z := Set.Finite.exists_finset
    ((Set.finite_range fun φ : k₂ →ₐ[ℚ] ℂ => φ θ).subset fun _ ⟨g, _, e⟩ => ⟨g.1.toRingHom.toRatAlgHom.comp k₂.val, e⟩)
  have h2 : ∀ σ : ℂ ≃+* ℂ, (∏ z ∈ O, (X - C z)).map σ.toRingHom = ∏ z ∈ O, (X - C (σ z)) := fun σ => by simp [Polynomial.map_prod]
  have h3 : ∀ g ∈ H, ∀ j, g.1 ((∏ z ∈ O, (X - C z)).coeff j) = (∏ z ∈ O, (X - C z)).coeff j := fun g u j =>
    (coeff_map g.1.toRingHom j).symm.trans (congrArg (coeff · j) ((h2 g.1).trans (Finset.prod_nbij' g.1 g⁻¹.1
      (fun z v => ((hO z).1 v).elim fun g' w => (hO _).2 ⟨g * g', H.mul_mem u w.1, congrArg g.1 w.2⟩)
      (fun z v => ((hO z).1 v).elim fun g' w => (hO _).2 ⟨g⁻¹ * g', H.mul_mem (H.inv_mem u) w.1, congrArg g⁻¹.1 w.2⟩)
      (fun z _ => g.1.symm_apply_apply z) (fun z _ => g.1.apply_symm_apply z) fun _ _ => rfl)))
  haveI := H.fintypeOfIndexNeZero i
  obtain ⟨k', a1, a2, a3, a4Impl⟩ := f1 k (∏ z ∈ O, (X - C z)).support (fun j => (∏ z ∈ O, (X - C z)).coeff j)
    (Finset.univ.image fun (q : matrixInProof_61 k ⧸ H) j => q.out.1 ((∏ z ∈ O, (X - C z)).coeff j)) fun σ u => by
      obtain ⟨g, e⟩ := QuotientGroup.mk_out_eq_mul H ⟨σ, matrixIff_2.2 u⟩
      exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, funext fun j => by rw [e]; exact congrArg σ (h3 g.1 g.2 j)⟩
  refine ⟨k', a1, a2, a3.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm)), fun g u => ?_⟩
  have h4 : (∏ z ∈ O, (X - C z)).map g.1.toRingHom = ∏ z ∈ O, (X - C z) := Polynomial.ext fun j => (coeff_map _ j).trans
    (matrixIff_2.1 u _ ((em _).elim (fun v => a4Impl ⟨j, v⟩) fun v => notMem_support_iff.1 v ▸ zero_mem k'))
  have h5 := congrArg (eval (g.1 θ)) ((h2 g.1).symm.trans h4)
  rw [eval_prod, eval_prod, Finset.prod_eq_zero ((hO θ).2 ⟨1, H.one_mem, rfl⟩) (by simp), eq_comm, Finset.prod_eq_zero_iff] at h5
  obtain ⟨_, v, e⟩ := h5
  obtain ⟨g', w, rfl⟩ := (hO _).1 v
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at e
  exact (H.mul_mem_cancel_left (H.inv_mem w)).1 (h1 _ ((congrArg g'⁻¹.1 e).trans (g'.1.symm_apply_apply _)))

variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {y : MatrixMvPolynomialCondition D.n ℝ} {k : snocLast}
theorem vEqAlgebraicIndependent (c2 : F.C2Impl) (h : y ∈ D.X) {β : memPts D.n} (b : β ∈ D.subMembership 3) (e : arithmeticAction β y = y) : β = 1 := by
  have w : D.submoduleSubmodule ⊥ y = {y} := Set.eq_singleton_iff_unique_mem.2 ⟨TorCondition.yMemSubmoduleSubmodule h, fun x u => sub_eq_zero.1
    ((submoduleIff (W := ⊥)).2 (fun a v => (Submodule.mem_bot ℚ).1 v ▸ funext fun _ => Rat.cast_zero) u.2)⟩
  have := (c2 D ⊥ y β b ⟨TorCondition.submoduleMemBot h, fun _ _ _ => bot_le⟩ (by rw [w, Set.image_singleton, e])).2
  exact Units.ext (ext_iff_mulVec.2 fun a => injectiveMatrix ((castInProof _ a).trans ((this _ (cenIff.2 fun x u => by
    rw [(Submodule.mem_bot ℚ).1 u, valueEqZero, zero_mulVec])).trans (congrArg zeroLocusGt (one_mulVec a).symm))))
theorem matrixEqExp (m0 : modelInProof_2) {σ y' u u'} (a : C.SrcTgtCoreConditionToRData σ y y u) (b : C.SrcTgtCoreConditionToRData σ y y' u') :
    ∃ β ∈ D.subMembership 3, y' = arithmeticAction β y ∧ ∀ N, 0 < N → expSym N (u' N) (β.1 * u N) := by
  simpa using (m0 D (linExpSym C) σ y y u a).2.1 1 (one_mem _) y' u' ((TorCondition.arithmeticActionEqEval y).symm ▸ b)
theorem toPIdentity (c2 : F.C2Impl) (m0 : modelInProof_2) {σ u u'} (a : C.SrcTgtCoreConditionToRData σ y y u) (b : C.SrcTgtCoreConditionToRData σ y y u') (N : ℕ) (p : 0 < N) : expSym N (u' N) (u N) := by
  obtain ⟨β, b1Impl, b2Impl, b3Impl⟩ := matrixEqExp m0 a b
  simpa [vEqAlgebraicIndependent c2 (C.wf _ _ _ _ a).1 b1Impl b2Impl.symm] using b3Impl N p
theorem subMembershipLePow {M M' : ℕ} (d : M ∣ M') : D.subMembership M' ≤ D.subMembership M := Subgroup.closure_mono fun _ h => ⟨h.1, expSym_4 d h.2⟩
theorem idealMembership_2 (lv : F.CanonicalHeightsImpl) (c2 : F.C2Impl) (m0 : modelInProof_2) (univPiFinset : ArithmeticActionSpanBoundCondition) (h : C.subalgebraInProof k y) {M : ℕ} (p : 0 < M) (d : 3 ∣ M) : ∃ k₂ : snocLast,
    FiniteDimensional ℚ k₂ ∧ ∀ σ ∈ matrixInProof_61 k₂, ∀ u, C.SrcTgtCoreConditionToRData σ y y u → expSym M (u M) 1 := by
  obtain ⟨B, z⟩ := C.base M p d
  haveI := h.2.1
  haveI := IntermediateField.adjoin.finiteDimensional z.isIntegral
  have a1 : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ M) = C.ζ M → ∀ u, C.SrcTgtCoreConditionToRData σ y y u → ∃ β ∈ D.subMembership 3, arithmeticAction β y ∈ D.X ∧ expSym M (β.1 * u M) 1 ∧
      SiegelModularVarieties.IdealIndRenameBindData (fun i => σ (C.θ M y i)) (C.θ M (arithmeticAction β y)) := fun σ e u m => by
    obtain ⟨y', u', m', c⟩ := (C.ex M σ p d e).1 y h.1
    obtain ⟨β, b1Impl, rfl, b3Impl⟩ := matrixEqExp m0 m m'
    exact ⟨β, b1Impl, (C.wf _ _ _ _ m').2.1, expSym_2 (isSymmInProof (b3Impl M p)) c, ((C.ex M σ p d e).2 _ _ _ m' c).2.2⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (B.model.ne y h.1)
  have a2 : ∀ i, IsIntegral ℚ (C.θ M y i / C.θ M y j) := fun i => by
    haveI : Countable (memPts D.n) := (Units.val_injective (α := FlipCondition D.n ℤ)).countable (β := Fin D.n → Fin D.n → ℤ)
    refine isIntegral_trans (A := ↥(k ⊔ ℚ⟮C.ζ M⟯)) _ (IsAlgebraic.isIntegral ((SiegelModularVarieties.F.isAlgebraicFinrankBoundMap SiegelModularVarieties.F.cardinalInProof (k ⊔ ℚ⟮C.ζ M⟯).toSubfield
      N.LeOrderSmulMonomialOneEqTheory.logLeFinrank).2.1 _ ((Set.countable_range fun β => C.θ M (arithmeticAction β y) i / C.θ M (arithmeticAction β y) j).mono ?_)))
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨u, m⟩ := (univPiFinset D C k y h).2.1 σ fun a v => s a (le_sup_left (α := snocLast) v)
    obtain ⟨β, -, -, -, b⟩ := a1 σ (s _ (le_sup_right (α := snocLast) (IntermediateField.mem_adjoin_simple_self ℚ _))) u m
    exact ⟨β, (CountGeneralPositionCondition.mulDivMulLeftMulNeZeroIffLeftEq b i j).trans (map_div₀ σ _ _).symm⟩
  refine ⟨.adjoin ℚ (insert (C.ζ M) (Set.range fun i => C.θ M y i / C.θ M y j)), IntermediateField.finiteDimensional_adjoin
    (Set.forall_mem_insert.2 ⟨z.isIntegral, Set.forall_mem_range.2 a2⟩), fun σ s u m => ?_⟩
  replace s := fun a v => matrixIff_2.1 s a (IntermediateField.subset_adjoin ℚ _ v)
  obtain ⟨β, b1Impl, b2Impl, b3Impl, t, t0, b4Impl⟩ := a1 σ (s _ (.inl rfl)) u m
  obtain ⟨γ, c1, hAddEqBy⟩ := (B.sep y h.1 _ b2Impl).1 ⟨t * σ (C.θ M y j) / C.θ M y j, div_ne_zero (mul_ne_zero t0 (σ.map_ne_zero_iff.2 hj)) hj,
    b4Impl.trans (funext fun i => by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_mul_comm, ← s (C.θ M y i / C.θ M y j) (.inr ⟨i, rfl⟩),
        mul_left_comm, ← map_mul, div_mul_cancel₀ _ hj])⟩
  obtain rfl : γ = β := inv_mul_eq_one.1 (vEqAlgebraicIndependent c2 h.1 (mul_mem (inv_mem (subMembershipLePow d c1)) b1Impl) (by
    rw [TorCondition.arithmeticActionIdentity, hAddEqBy, ← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval]))
  exact expSym_2 (one_mul (u M) ▸ isSymmInProof (expSym_5 (((lv D M).1 γ).1 c1).2 expSym_3) :) b3Impl
theorem rep (c2 : F.C2Impl) (m0 : modelInProof_2) (univPiFinset : ArithmeticActionSpanBoundCondition) (tendstoGtAtTop_2 : ExpSymSubgroupCondition) (h : C.subalgebraInProof k y) :
    ∃ ρ : matrixInProof_61 k → ℕ → FlipCondition D.n ℤ, (∀ g, C.SrcTgtCoreConditionToRData g.1 y y (ρ g)) ∧ InlCondition D ρ := by
  choose ρ m using fun g : matrixInProof_61 k => (univPiFinset D C k y h).2.1 g.1 (matrixIff_2.1 g.2)
  exact ⟨ρ, m, fun g => have w := C.wf _ _ _ _ (m g); ⟨w.2.2.1, fun N p => ⟨toPIdentity c2 m0 (u := fun _ => 1) ((C.one y h.1 _ _).2
    ⟨1, one_mem _, (TorCondition.arithmeticActionEqEval y).symm, fun _ _ => expSym_3⟩) (m 1) N p, fun N' d => w.2.2.2.1 N' N p d,
    fun g' => toPIdentity c2 m0 (C.mul _ _ _ _ _ _ _ (m g') (m g)) (m (g * g')) N p, fun a => (w.2.2.2.2 N p a).1,
    fun z c => tendstoGtAtTop_2 D C _ _ _ _ (m g) z (fun x => ext_iff_mulVec.2 fun b => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, (c x trivial).2 b trivial]) N p⟩⟩⟩
theorem valuationLeOne_6 {k' : snocLast} (h : C.subalgebraInProof k y) (l : k ≤ k') (f : FiniteDimensional ℚ k') : C.subalgebraInProof k' y :=
  ⟨h.1, f, l h.2.2.1, fun i j => l (h.2.2.2 i j)⟩
theorem normLeHeight {k' : snocLast} {η η' : ℝ} (h : C.DerivationMvPolynomialCondition k y η) (l : k ≤ k') (e : η ≤ η') : C.DerivationMvPolynomialCondition k' y η' :=
  ⟨h.1.trans e, h.2.imp fun _ h => ⟨h.1, fun i => ⟨l (h.2 i).1, (h.2 i).2.1, fun σ => ((h.2 i).2.2 σ).trans (Real.exp_le_exp.2 e)⟩⟩⟩
theorem coeffLeCard {p E E' M M' : ℕ} {v : MatrixSubmoduleArithmeticAction p} {x : MatrixMvPolynomialCondition D.n ℝ} (h : MatrixTranslateIsSymmPhaseCases C v E M' x y) (l : E ≤ E') (d : M ∣ M') :
    MatrixTranslateIsSymmPhaseCases C v E' M x y := fun κ m f a b => by
  obtain ⟨α, j, a1, a2, a3, ⟨i, A, a4Impl⟩, ackBound_2⟩ := h κ m f ⟨a.1, a.2.1, fun γ u => a.2.2 γ (subMembershipLePow d u)⟩ b
  obtain ⟨c, rfl⟩ := d
  have : (0 : ℝ) < E := Nat.cast_pos.2 ((pow_pos v.hp.1.pos j).trans_le a2)
  refine ⟨α, j, a1, a2.trans l, a3, ⟨i, (c : ℤ) • A, a4Impl.trans (Matrix.ext fun _ _ => by
    simp only [SubgroupZModCondition.isAlgebraicIff, Matrix.smul_apply, map_apply, smul_eq_mul]; push_cast; ring)⟩, ackBound_2.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 v.hp.1.pos) (by gcongr))
      (pow_nonneg (Real.iSup_nonneg fun _ => v.ν.nonneg _) κ))⟩
variable (S : EvenAevalIdentityValuationData)
theorem existsFiniteDimensionalFinrank (f1 : ThetaFunctions.hcoordEach) (lv : F.CanonicalHeightsImpl) (c2 : F.C2Impl) (m0 : modelInProof_2) (univPiFinset : ArithmeticActionSpanBoundCondition) (tendstoGtAtTop_2 : ExpSymSubgroupCondition) {M Y : ℕ} {𝒢 : subalgebraInProof_8 D M} {η : ℝ}
    (h : (S.C D).subalgebraInProof k y) (h' : (S.C D).DerivationMvPolynomialCondition k y η) (p : 0 < M) (d : 3 ∣ M) (g : ∀ ρ : matrixInProof_61 k → _, (∀ g, (S.C D).SrcTgtCoreConditionToRData g.1 y y (ρ g)) →
      InlCondition D ρ → ∃ G₁ : Subgroup (matrixInProof_61 k), G₁.index ≠ 0 ∧ G₁.index ≤ Y ∧ ∀ g ∈ G₁, (ρ g (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢) :
    ∃ k' : snocLast, FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ finrank ℚ k * Y ∧ ∀ (k'' : snocLast) (X : ℝ), FiniteDimensional ℚ k'' → k' ≤ k'' →
      η ≤ X → finrank ℚ k'' ≤ X → SubfieldIntermediateFieldCondition S M 𝒢 k'' X y := by
  obtain ⟨ρ, m, r⟩ := rep c2 m0 univPiFinset tendstoGtAtTop_2 h
  obtain ⟨G₁, g1, g2, continuousLinearMapInProof⟩ := g ρ m r
  have p3Impl := pow_pos p 3
  obtain ⟨k₂, _, o⟩ := idealMembership_2 lv c2 m0 univPiFinset h p3Impl (d.trans (dvd_pow_self M three_ne_zero))
  let φ : matrixInProof_61 k →* FlipCondition D.n (ZMod (M ^ 3)) := ⟨⟨fun g => (ρ g (M ^ 3)).map (Int.castRingHom _), (expSymIffCastRingHom.1 ((r 1).2 _ p3Impl).1).trans
    (Matrix.map_one _ (map_zero _) (map_one _))⟩, fun g g' => (expSymIffCastRingHom.1 (((r g).2 _ p3Impl).2.2.1 g')).trans Matrix.map_mul⟩
  have i := Subgroup.index_dvd_of_le (le_sup_left : G₁ ≤ G₁ ⊔ φ.ker)
  haveI := h.2.1
  obtain ⟨k', a1, a2, a3, a4Impl⟩ := gMemH f1 (k₂ := k₂) (ne_zero_of_dvd_ne_zero g1 i) fun g u => Subgroup.mem_sup_right
    ((expSymIffCastRingHom.1 (o _ u _ (m g))).trans (Matrix.map_one _ (map_zero _) (map_one _)))
  refine ⟨k', a1, a3.trans (Nat.mul_le_mul_left _ ((Nat.le_of_dvd g1.bot_lt i).trans g2)), fun k'' X f l e e' =>
    ⟨valuationLeOne_6 h (a2.trans l) f, normLeHeight h' (a2.trans l) e, e', fun u ⟨σ, s, w⟩ => ?_⟩⟩
  obtain ⟨a, u1, b, primrecGtUnpair, wittVector⟩ := Subgroup.mem_sup_of_normal_right.1 (a4Impl ⟨σ, matrixIff_2.2 fun a v => s a (l (a2 v))⟩
    (matrixIff_2.2 fun a v => s a (l v)))
  have := congrArg φ wittVector
  rw [map_mul, primrecGtUnpair, mul_one] at this
  exact Set.mem_of_eq_of_mem ((expSymIffCastRingHom.1 (toPIdentity c2 m0 (m ⟨σ, _⟩) w _ p3Impl)).trans this.symm) (continuousLinearMapInProof a u1)
variable {S} {U 𝔱 : CoeffConstantZeroCondition D.n} {t x δ} {E E' : ℕ}
theorem _root_.PureShimura.SpecialClosureComplexity.DimFinrankCondition.le (h : DimFinrankCondition D y U t E x 𝔱 δ) (l : E ≤ E') : DimFinrankCondition D y U t E' x 𝔱 δ :=
  ⟨h.tor, ⟨h.reg.1, h.reg.2.1.imp fun _ u => ⟨u.1.trans l, u.2⟩, h.reg.2.2⟩, h.sub⟩
theorem submoduleIffSubmoduleMembershipMem (c : D.cenImpl 𝔱 = 𝔱) {z} (u : z ∈ submoduleInProof_2 𝔱) : ∀ a ∈ 𝔱, HdImpl D z a := fun a v =>
  submoduleIff_4.1 (c.symm ▸ submoduleMembership v : isAdicCompleteIdeal a ∈ submoduleInProof_2 (D.cenImpl 𝔱)) z u
theorem _root_.PureShimura.SpecialClosureComplexity.DimFinrankCondition.topEqAlg (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (h : DimFinrankCondition D y U t E x 𝔱 δ) : ∀ z ∈ D.X, W.aevalIff_2 δ z = z ↔ z = x := by
  have a : ∀ z, W.aevalIff_2 δ z = z ↔ z ∈ submoduleInProof_2 𝔱 := fun z => ⟨fun e => toRMemSubmodule.2 fun φ => (h.tor.2.2 _).2 ((matrixIdentity_24 φ δ z).symm.trans
    (congrArg _ e)), fun u => (submoduleIff (W := LinearMap.eqLocus (matrixInProof_4 δ).mulVecLin LinearMap.id)).2 (fun b v =>
      (matrixIdentity_8 δ b).trans (congrArg isAdicCompleteIdeal ((h.tor.2.2 b).1 v))) u⟩
  have b : ∀ z ∈ submoduleInProof_2 𝔱, AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData D 𝔱 0 z := fun z u => ⟨aevalIff_16 ▸ zero_mem _, fun c v _ => submoduleIffSubmoduleMembershipMem h.tor.2.1 u c v⟩
  exact fun z u => (a z).trans ⟨fun v => LeAddOneMapMonoTheory.xEqY_17 dimInProof_3 (submoduleSpanInduction h.tor.1) ⟨u, sub_mem v h.tor.1.2.2⟩ (b z v) (b x h.tor.1.2.2),
    fun e => e ▸ h.tor.1.2.2⟩
theorem powDivisibility_3 {q : ℕ} (h : q.Coprime 3) (B : ℕ) : ∃ M₀, 0 < M₀ ∧ 3 ∣ M₀ ∧ M₀.Coprime q ∧ ∀ M ≤ B, 0 < M → M.Coprime q → M ^ 3 ∣ M₀ :=
  ⟨3 * ∏ M ∈ (Finset.Icc 1 B).filter (·.Coprime q), M ^ 3, Nat.mul_pos three_pos (Finset.prod_pos fun _ u =>
    pow_pos (Finset.mem_Icc.1 (Finset.mem_filter.1 u).1).1 3), dvd_mul_right _ _, h.symm.mul_left (Nat.Coprime.prod_left fun _ u =>
      (Finset.mem_filter.1 u).2.pow_left 3), fun _ a b c => (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2
        ⟨Finset.mem_Icc.2 ⟨b, a⟩, c⟩)).mul_left 3⟩

theorem isoCore (f1 : ThetaFunctions.hcoordEach) (lv : F.CanonicalHeightsImpl) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (c2 : F.C2Impl) (m0 : modelInProof_2) (univPiFinset : ArithmeticActionSpanBoundCondition) (t1 : CoreConditionSpanInsertCondition) (submoduleInProof_36 : ValuationPrimesExpSymCondition)
    (tendstoGtAtTop_2 : ExpSymSubgroupCondition) (S : EvenAevalIdentityValuationData) : ExtSubalgebraCondition_2 S := by
  intro iso absoluteValueEqNorm core engelBound D U₀ D' factInProof_3 s1 cr s2
  obtain ⟨n, core⟩ := core D D' cr
  obtain ⟨subalgebraMatrixOfReal, engelBound⟩ := engelBound D cr n
  obtain ⟨spanBoundSubmodule, iso⟩ := iso D cr
  obtain ⟨c, core⟩ := core ((2 * spanBoundSubmodule + 4) * subalgebraMatrixOfReal)
  obtain ⟨countablePolynomial, absoluteValueEqNorm⟩ := absoluteValueEqNorm (n + 1) D U₀ D' factInProof_3 s1 cr s2
  haveI : NumberField (⊥ : snocLast) := ⟨⟩
  obtain ⟨c₁, b1Impl⟩ : PbImpl fun W => (3 * (W + (NumberField.discr (⊥ : snocLast)).natAbs)) ^ countablePolynomial := by pb
  obtain ⟨c₂, b2Impl⟩ : PbImpl fun W => (3 * ((W + W ^ c₁ + 2) ^ c + W * W ^ c₁ + W)) ^ countablePolynomial := by pb
  obtain ⟨c₃, b3Impl⟩ : PbImpl fun W => (W + W ^ c₁ + W ^ c₂ + 2) ^ c + W ^ c₁ * W ^ c₂ := by pb
  obtain ⟨c₄, b4Impl⟩ : PbImpl fun W => W ^ c₃ * (3 * W ^ c₃ + W) ^ c₃ := by pb
  refine ⟨2 * c₄, fun y hy y' hy' k η U U' t B β e e' ψ i1Impl h1 i2Impl h2 gp ex totalDegreeIffEval mapDomainEqDegree prodEqZero => ?_⟩
  specialize absoluteValueEqNorm y hy y' hy' k η U U' t B β e e' ψ i1Impl h1 i2Impl h2 gp ex totalDegreeIffEval mapDomainEqDegree prodEqZero
  have x0 : ∀ W : ℕ, finrank ℚ k + η + B + 2 ≤ W → finrank ℚ k ≤ W ∧ B ≤ W ∧ 2 ≤ W ∧ η ≤ W := fun W w => by
    have := h1.1
    have : (0 : ℝ) ≤ B := B.cast_nonneg
    have : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
    exact ⟨Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith), Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith),
      Nat.cast_le.1 (show ((2 : ℕ) : ℝ) ≤ _ by push_cast; linarith), by linarith⟩
  have x2Impl : (2 : ℝ) ≤ finrank ℚ k + η + B + 2 := le_add_of_nonneg_left (by have := h1.1; positivity)
  beta_reduce at absoluteValueEqNorm ⊢
  generalize (finrank ℚ k + η + B + 2 : ℝ) = X at absoluteValueEqNorm x0 x2Impl
  have valuationLePow : ∀ (d : ℤ) (r W W' a : ℕ), X ≤ W → W ≤ W' → d.natAbs ≤ W' → r ≤ W' →
      (a : ℝ) ≤ (X + Real.log |(d : ℝ)| + Real.log r) ^ countablePolynomial → a ≤ (3 * W') ^ countablePolynomial := fun d r W W' a w1Impl w2Impl submoduleExpSym submoduleInProof_20 h => by
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h
    rw [← Nat.cast_le (α := ℝ)] at w2Impl submoduleExpSym submoduleInProof_20 ⊢
    have := Real.log_le_self (Nat.cast_nonneg d.natAbs)
    have := Real.log_le_self (Nat.cast_nonneg r)
    exact h.trans ((pow_le_pow_left₀ (by positivity) (by push_cast; linarith) countablePolynomial).trans_eq (Nat.cast_pow _ _).symm)
  have fx : ∀ {z} {V : CoeffConstantZeroCondition D.n} {σ u}, (∀ a ∈ V, HdImpl D z a) → (S.C D).SrcTgtCoreConditionToRData σ z z u → MatrixSubmoduleCondition_5 V u := fun h m N p a v i =>
    t1 D _ _ _ _ m a (h _ v) N i p
  have pair : ∀ W r : ℕ, X ≤ W → r ≤ W → 0 < r → 3 ∣ r → ∃ q N, q.Coprime r ∧ N + q ≤ W ^ c₃ ∧ MatrixSubmoduleCondition_6 ψ q N := fun W r w1Impl w2Impl tendstoGtAtTop addBound => by
    obtain ⟨submoduleExpSym, submoduleInProof_20, hValuationEqMax, mvPolynomialEval⟩ := x0 W w1Impl
    obtain ⟨p, v, E₁, P, p1, p2, p3Impl⟩ := absoluteValueEqNorm ⊥ r (by simp) tendstoGtAtTop
    replace p2 := (valuationLePow _ r W _ (p + E₁) w1Impl le_self_add le_add_self (w2Impl.trans le_self_add) (by exact_mod_cast p2)).trans (b1Impl W hValuationEqMax)
    obtain ⟨K, _, k1Impl, k2Impl⟩ := core y y' U U' t W β e e' ψ P ⟨⟨gp.evalInProof_2.1, gp.evalInProof_2.2.imp fun _ u => ⟨u.1.trans submoduleInProof_20, u.2⟩⟩, gp.fullEqSingle.1,
      fun i => (gp.fullEqSingle.2.1 i).trans (Int.ofNat_le.2 submoduleInProof_20), gp.fullEqSingle.2.2⟩ ex (totalDegreeIffEval.imp fun _ u => ⟨u.1.trans submoduleInProof_20, u.2⟩) mapDomainEqDegree
    have c1 := v.hp.1.coprime_iff_not_dvd.2 p1
    obtain ⟨x, 𝔱, δ, q1Impl, q2Impl, q3Impl, -⟩ := p3Impl 3 ⟨three_pos, dvd_rfl, (c1.coprime_dvd_right addBound).symm⟩
    have k3 := (k2Impl p E₁ x 𝔱 δ v.hp.1 q1Impl q2Impl q3Impl).1.trans (Nat.pow_le_pow_left (show _ ≤ W + W ^ c₁ + 2 by omega) c)
    obtain ⟨p', v', E₂, P', primrecGtPair, primrecGt, mulVecAddMulVecSmul⟩ := absoluteValueEqNorm K (r * p) (k1Impl.trans n.le_succ) (Nat.mul_pos tendstoGtAtTop v.hp.1.pos)
    replace primrecGt := (valuationLePow _ _ W _ (p' + E₂) w1Impl le_add_self (k3.trans (le_self_add.trans le_self_add)) ((Nat.mul_le_mul w2Impl
      (le_self_add.trans p2)).trans (le_add_self.trans le_self_add)) (by exact_mod_cast primrecGt)).trans (b2Impl W hValuationEqMax)
    have c3Impl := c1.mul_left (v'.hp.1.coprime_iff_not_dvd.2 primrecGtPair).coprime_mul_right_right
    have ne : p ≠ p' := fun e => primrecGtPair (e ▸ dvd_mul_left p r)
    have nlImpl := isLeast_csInf (s := {N | MatrixSubmoduleCondition_6 ψ (p * p') N}) (existsFinMatrix dimInProof_2 gp.evalInProof_2.1.1 ex.1 mapDomainEqDegree _)
    generalize sInf {N | MatrixSubmoduleCondition_6 ψ (p * p') N} = N at nlImpl
    obtain ⟨M₀, m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩ := powDivisibility_3 (c3Impl.coprime_dvd_right addBound) (N ^ c)
    obtain ⟨x, 𝔱, δ, q1Impl, q2Impl, q3Impl, -, q4Impl, -⟩ := p3Impl M₀ ⟨m1, prodEqMul, maxLeMaxRightMap.coprime_mul_right_right⟩
    obtain ⟨x', divisorsInProof_3, δ', -, q5, q6, hSubmoduleIdentity_4, -, matrixGt_5⟩ := mulVecAddMulVecSmul M₀ ⟨m1, prodEqMul, maxLeMaxRightMap.coprime_mul_left_right⟩
    replace q2Impl := q2Impl.le (E' := E₁ + E₂) le_self_add
    replace q5 := q5.le (E' := E₁ + E₂) le_add_self
    refine ⟨p * p', N, c3Impl, le_trans (Nat.add_le_add ?_ (Nat.mul_le_mul (le_self_add.trans p2) (le_self_add.trans primrecGt))) (b3Impl W hValuationEqMax), nlImpl.1⟩
    obtain h | ⟨D₁, Γ, M, A, 𝒢, Y, d, R, g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog, liftExistsNatGe, impLieMem, subDep_3, finrankPosTransLe⟩ := (k2Impl p _ x 𝔱 δ v.hp.1 q1Impl q2Impl
      (q3Impl.imp fun _ u => ⟨u.1.trans le_self_add, u.2⟩)).2 p' x' divisorsInProof_3 δ' N v'.hp.1 ne (c3Impl.coprime_dvd_right addBound) q5
        (q6.imp fun _ u => ⟨u.1.trans le_add_self, u.2⟩) hSubmoduleIdentity_4 nlImpl
    · exact h.trans (Nat.pow_le_pow_left (by omega) c)
    have y1Impl : ∀ a i, a ≤ Y ^ i → i ≤ 2 * spanBoundSubmodule + 4 → (a : ℝ) ≤ Y ^ (2 * spanBoundSubmodule + 4) := fun a i u w => by
      exact_mod_cast u.trans (Nat.pow_le_pow_right (by omega) w)
    have sp : ∀ {x differentiableAtInProof_34 δ}, DimFinrankCondition D y U t (E₁ + E₂) x differentiableAtInProof_34 δ → differentiableAtInProof_34 = 𝔱 ∨ differentiableAtInProof_34 = divisorsInProof_3 → ∃ k' : snocLast, FiniteDimensional ℚ k' ∧
        finrank ℚ k' ≤ Y ^ (spanBoundSubmodule + 1) ∧ ∀ k'' : snocLast, FiniteDimensional ℚ k'' → k' ≤ k'' → (finrank ℚ k'' : ℝ) ≤ Y ^ (2 * spanBoundSubmodule + 4) →
          SubfieldIntermediateFieldCondition S M 𝒢 k'' (Y ^ (2 * spanBoundSubmodule + 4)) x := fun T o => by
      obtain ⟨N', n1, n2Impl⟩ := T.reg.2.1
      obtain ⟨k₁, a1, a2, a3⟩ := iso _ _ N' T.reg.1 n2Impl T.tor.1.1 (T.topEqAlg dimInProof_3)
      have a4Impl := Nat.pow_le_pow_left (show N' + 2 ≤ Y by omega) spanBoundSubmodule
      obtain ⟨k', ackBound_2, ackBound_3, a7⟩ := existsFiniteDimensionalFinrank S f1 lv c2 m0 univPiFinset tendstoGtAtTop_2 a1 a3 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => finrankPosTransLe _ ρ (fun _ _ => 0) r
        (o.elim (fun e => .inl fun g => e ▸ fx (submoduleIffSubmoduleMembershipMem T.tor.2.1 T.tor.1.2.2) (m g))
          fun e => .inr (.inl fun g => e ▸ fx (submoduleIffSubmoduleMembershipMem T.tor.2.1 T.tor.1.2.2) (m g)))
      exact ⟨k', ackBound_2, ackBound_3.trans (Nat.mul_le_mul_right Y (a2.trans a4Impl)), fun k'' f l =>
        a7 k'' _ f l (by exact_mod_cast y1Impl _ _ a4Impl (by omega))⟩
    obtain ⟨k₁, _, a1, a2⟩ := sp q2Impl (.inl rfl)
    obtain ⟨k₂, _, a3, a4Impl⟩ := sp q5 (.inr rfl)
    obtain ⟨ρ', m', r'⟩ := rep c2 m0 univPiFinset tendstoGtAtTop_2 i2Impl
    obtain ⟨k₃, _, ackBound_2, ackBound_3⟩ := existsFiniteDimensionalFinrank S f1 lv c2 m0 univPiFinset tendstoGtAtTop_2 i1Impl h1 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => finrankPosTransLe _ ρ ρ' r (.inr (.inr ⟨r', fun g =>
      ⟨submoduleInProof_36 D _ _ _ _ U (m g) gp.evalInProof_2.1.1, fx (fun a u => gp.fullEqSingle.1.2 a u.1 ((mulVecDotProductEq _ _).trans (neg_eq_zero.2 u.2))) (m g),
        prodEqZero _ _ _ (matrixIff_2.1 g.2) (m g) (m' g)⟩⟩))
    have a7 := y1Impl _ _ ((IntermediateField.finrank_sup_le (k₁ ⊔ k₂) k₃).trans ((Nat.mul_le_mul ((IntermediateField.finrank_sup_le
      k₁ k₂).trans (Nat.mul_le_mul a1 a3)) (ackBound_2.trans (Nat.mul_le_mul_right Y (show _ ≤ Y by omega)))).trans_eq (by ring))) le_rfl
    have ackBound_5 := y1Impl Y 1 (pow_one Y).ge (by omega)
    have valuationBoundContainsSpecialLe := modelInProof M subgroupInProof_2 g1.2.2.1.1 continuousLinearMapInProof
    obtain ⟨f1, f2, f3Impl, f4, f5, pairIdentity_2, ι, Y', valueEqZero_24, subgroupRelFderivIdentity, subgroupRelFderivIdentity_2⟩ := g1
    have := engelBound D₁ _ Γ M A 𝒢 (k₁ ⊔ k₂ ⊔ k₃) x y x' p p' v v' _ Y d R ⟨f1, f2, f3Impl, f4.trans ackBound_5, f5.trans ackBound_5, pairIdentity_2.trans ackBound_5, ι, Y', valueEqZero_24,
      subgroupRelFderivIdentity.trans ackBound_5, subgroupRelFderivIdentity_2⟩ g2 (a2 _ inferInstance (le_sup_left.trans le_sup_left) a7) (ackBound_3 _ _ inferInstance le_sup_right
        (mvPolynomialEval.trans (y1Impl W 1 (by rw [pow_one]; omega) (by omega))) a7) (a4Impl _ inferInstance (le_sup_right.trans le_sup_left) a7) ne continuousLinearMapInProof
      (by exact_mod_cast y1Impl (E₁ + E₂ + Y + p + p') 2 (by nlinarith) (by omega)) (coeffLeCard q4Impl le_self_add valuationBoundContainsSpecialLe)
      (coeffLeCard matrixGt_5 le_add_self valuationBoundContainsSpecialLe) impLieMem subDep_3
    rw [← pow_mul] at this
    exact absurd (by exact_mod_cast this) liftExistsNatGe.not_ge
  obtain ⟨W, w1Impl, w2Impl, submoduleExpSym⟩ : ∃ W : ℕ, X ≤ W ∧ 3 ≤ W ∧ W ≤ X ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans x2Impl)
    have := Nat.le_ceil X
    exact ⟨⌈X⌉₊ + 1, by push_cast; linarith, Nat.succ_le_succ (Nat.cast_le.1 (x2Impl.trans this :)), by push_cast; nlinarith⟩
  obtain ⟨q, N, q1Impl, q2Impl, q3Impl, j, q4Impl⟩ := pair W 3 w1Impl w2Impl three_pos dvd_rfl
  obtain ⟨q', N', q5, q6, hSubmoduleIdentity_4, j', matrixGt_5⟩ := pair (3 * W ^ c₃ + W) (3 * q) (w1Impl.trans (Nat.cast_le.2 le_add_self)) (by omega)
    (Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun e => by simp [e] at q1Impl)) (dvd_mul_right _ _)
  obtain ⟨a, b, h⟩ := Nat.Coprime.cast (R := ℤ) (q5.coprime_mul_left_right.pow j' j)
  refine ⟨N * N', ⟨Nat.mul_pos q3Impl hSubmoduleIdentity_4, 0, fun i l => ?_⟩, ?_⟩
  · convert ((matrixGt_5 i l).smul (a * N)).add ((q4Impl i l).smul (b * N')) using 1
    have := congrArg (Int.cast (R := ℂ)) h
    simp only [Matrix.smul_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast at this ⊢
    linear_combination -(N * N' * ψ i l) * this
  · rw [pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ W.cast_nonneg submoduleExpSym c₄)
    exact_mod_cast (Nat.mul_le_mul (le_self_add.trans q2Impl) (le_self_add.trans q6)).trans (b4Impl W (by omega))

end PureShimura.SpecialClosureComplexity.R
