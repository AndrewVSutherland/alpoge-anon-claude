import P.PureShimuraVarieties.GeneralPosition.YU
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
open Matrix Module PureShimura.L PureShimura.Dt
open SiegelModularVarieties (IdealIndRenameBindData)

variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem cenIff_2 (h : y ∈ D.X) {a : MatrixMvPolynomialCondition D.n ℚ} : a ∈ D.cenImpl (D.subDep y) ↔ HdImpl D y a := by
  refine ⟨fun e => submoduleIff_4.1 (submoduleMembership e) y (subDep_2 h).2.2, fun e => cenIff.2 fun x hx => ?_⟩
  have s : D.Sub (LinearMap.ker (ad D.L ℚ a).mulVecLin) := fun z (b : ad D.L ℚ a *ᵥ z = 0) w (c : ad D.L ℚ a *ᵥ w = 0) =>
    show ad D.L ℚ a *ᵥ ad D.L ℚ z *ᵥ w = 0 by rw [arithmeticEqMvPolynomial, b, c, valueEqZero, zero_mulVec, mulVec_zero, add_zero]
  have m : y ∈ submoduleInProof_2 (LinearMap.ker (ad D.L ℚ a).mulVecLin) := toRMemSubmodule.2 fun φ => show ad D.L ℚ a *ᵥ (φ ∘ y) = 0 by
    rw [mulVecDotProductEq, ← matrixIdentityMapNegEq, show ad D.L ℝ y *ᵥ isAdicCompleteIdeal a = 0 from e, neg_eq_zero]
    exact funext fun _ => φ.map_zero
  have l : D.subDep y ≤ LinearMap.ker (ad D.L ℚ a).mulVecLin := sInf_le ⟨s, m⟩
  rw [mulVecDotProductEq, show ad D.L ℚ a *ᵥ x = 0 from l hx, neg_zero]

theorem ltOfLeOfNeSubAddCancel (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) : PrimesIntegralIdentityCondition := by
  refine fun D => ⟨fun U t y x tiImpl le ne hx p => lt_of_le_of_ne (sInf_le ⟨(subDep_2 tiImpl.1.1).2.1, ?_⟩) fun e => ne ?_,
    fun y hy => ⟨?_, fun N ⟨U, a, b, d⟩ => ⟨fun γ hγ => ?_, U, a, ?_, d⟩⟩⟩
  · exact sub_add_cancel x y ▸ add_mem (submoduleIff_2.2 le hx.2) (subDep_2 tiImpl.1.1).2.2
  · have c := cenIff.1 ((cenIff_2 hx.1).2 (p.2 _ p.1 (valueEqZero_5 _)))
    have k : ∀ w ∈ submoduleInProof_2 U, ad D.L ℝ x *ᵥ w ∈ (⊥ : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)) :=
      wMembership fun a ha => p.2 a ha (c a (e.ge (le ha)))
    refine le_bot_iff.1 ((((dimInProof_2 D U y).2 tiImpl).1 x hx).2 ⊥ (TorCondition.submoduleMemBot hx.1).2.1 fun w hw => ?_)
    have := mulVecLinApplyMulVecMulVecEq hx.1 hw.2
    rw [(Submodule.mem_bot ℝ).1 (k w hw.1), mulVec_zero, eq_comm, neg_eq_zero] at this
    exact this ▸ zero_mem _
  · obtain ⟨N, d⟩ := (addBound_3 D _ y (submoduleSpanInduction (subDep_2 hy))).1
    exact ⟨N, _, subDep_2 hy, (subDep_2 hy).2.1, d⟩
  · have auImpl := (((lv D 3).1 γ).1 hγ).1
    have is := (lv D 3).2 γ auImpl
    obtain ⟨c1, -, -, c2, -⟩ := mulVecLinArithmeticAction D D _ U y is (submoduleSpanInduction a)
    rw [TorCondition.matrixEqArithmeticAction] at c1 c2
    refine ⟨_, ⟨c1.1, c1.2.1, TorCondition.arithmeticActionMemSubmodule a.2.2⟩, ?_, TorCondition.mulVecLinInProof auImpl d⟩
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    refine c2.ge ⟨_, b z hz w hw, ?_⟩
    simp only [mulVecLin_apply]
    rw [mulVec_mulVec, is.2.2.1, mulVec_mulVec]
  · have l : D.subDep y ≤ U := sInf_le a.2
    have e : submoduleInProof_2 U ⊓ D.pp y = submoduleInProof_2 (D.subDep y) ⊓ D.pp y := by
      refine le_antisymm (fun w hw => ⟨?_, hw.2⟩) (inf_le_inf_right _ (submoduleIff_2.2 l))
      have := submoduleMembership_3 (L := D.L) (W := submoduleInProof_2 (D.subDep y)) (fun z hz w hw => submoduleMembership (b z hz w hw)) y a.2.2 _
        (wMembership (submoduleSpanInduction a).2.2 w hw.1)
      rw [mulVecLinApplyMulVecMulVecEq hy hw.2] at this
      exact neg_mem_iff.1 this
    rw [sd, minpolyIdentity, minpolyIdentity, e]

theorem mulDivMulLeftMulNeZeroIffLeftEq {κ : Type} {a b : κ → ℂ} (h : IdealIndRenameBindData a b) (i j : κ) : b i / b j = a i / a j := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0

theorem univPiFinset (f1 : ThetaFunctions.hcoordEach) : ArithmeticActionSpanBoundCondition := by
  classical
  intro D C k y ⟨hy, fkImpl, hζ, hr⟩
  have B := (C.base 3 three_pos dvd_rfl).1
  have one : ∀ x ∈ D.X, ∀ γ ∈ D.subMembership 3, C.SrcTgtCoreConditionToRData (RingEquiv.refl ℂ) x (arithmeticAction γ x) fun _ => γ.1 := fun x hx γ hγ =>
    (C.one x hx _ _).2 ⟨γ, hγ, rfl, fun N _ i j => by rw [sub_self]; exact dvd_zero _⟩
  have cjImpl : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ x x' v, C.SrcTgtCoreConditionToRData σ x x' v → IdealIndRenameBindData (fun i => σ (C.θ 3 x i)) (C.θ 3 x') :=
    fun σ h x x' v m => ((C.ex 3 σ three_pos dvd_rfl (h _ hζ)).2 x x' v m (C.wf _ _ _ _ m).2.2.1).2.2
  refine ⟨fun γ hγ => ?_, fun σ h => ?_, fun x S H => ?_⟩
  · have m := (C.wf _ _ _ _ (one y hy γ hγ)).2.1
    exact ⟨m, fkImpl, hζ, fun i j => mulDivMulLeftMulNeZeroIffLeftEq ((B.sep y hy _ m).2 ⟨γ, hγ, rfl⟩) i j ▸ hr i j⟩
  · obtain ⟨y', u, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl (h _ hζ)).1 y hy
    have m' := (C.wf _ _ _ _ m).2.1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (B.model.ne y' m')
    have e : ∀ i, C.θ 3 y' i / C.θ 3 y' j = C.θ 3 y i / C.θ 3 y j := fun i =>
      (mulDivMulLeftMulNeZeroIffLeftEq (cjImpl σ h _ _ _ m) i j).trans ((map_div₀ σ _ _).symm.trans (h _ (hr i j)))
    replace hj : C.θ 3 y' j ≠ 0 := hj
    have j0Impl : C.θ 3 y j ≠ 0 := fun z => by
      have := e j
      rw [div_self hj, z, div_zero] at this
      exact one_ne_zero this
    obtain ⟨γ, hγ, e'⟩ := (B.sep y' m' y hy).1 ⟨C.θ 3 y j / C.θ 3 y' j, div_ne_zero j0Impl hj, funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, e, div_mul_cancel₀ _ j0Impl]⟩
    have := C.mul _ _ _ _ _ _ _ m (one y' m' γ hγ)
    rw [← e'] at this
    exact ⟨_, this⟩
  · obtain ⟨_, -, _, m⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
    obtain ⟨k₁, a1, a2, a3, a4Impl⟩ := f1 k (Fin (C.r 3) × Fin (C.r 3)) (fun p => C.θ 3 x p.1 / C.θ 3 x p.2)
      (S.image fun z p => C.θ 3 z p.1 / C.θ 3 z p.2) fun σ hσ => by
        obtain ⟨x', hS, v, m⟩ := H σ hσ
        exact Finset.mem_image.2 ⟨x', hS, funext fun p => (mulDivMulLeftMulNeZeroIffLeftEq (cjImpl σ hσ _ _ _ m) _ _).trans (map_div₀ σ _ _).symm⟩
    exact ⟨k₁, ⟨(C.wf _ _ _ _ m).1, a1, a2 hζ, fun i j => a4Impl (i, j)⟩, a3.trans (Nat.mul_le_mul_left _ Finset.card_image_le)⟩

end PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
