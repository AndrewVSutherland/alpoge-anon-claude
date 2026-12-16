import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas
import P.EffectiveAbelianVarieties.EtaleCoordinates.AlgSmulPointsData
import P.EffectiveAbelianVarieties.EtaleCoordinates.ProductMapOfId
import P.EffectiveAbelianVarieties.EtaleCoordinates.RangeIdentity
import P.EffectiveAbelianVarieties.EtaleCoordinates.MvPolynomialEqAeval
import P.EffectiveAbelianVarieties.EtaleCoordinates.OpensDimCondition
import P.EffectiveAbelianVarieties.EtaleCoordinates.AllData
import P.EffectiveAbelianVarieties.EtaleCoordinates.PullbackAssoc
import P.EffectiveAbelianVarieties.EtaleCoordinates.PIdentity
import P.EffectiveAbelianVarieties.EtaleCoordinates.ToMulProductMap
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.ExpLtMatrix
import P.EffectiveAbelianVarieties.ComplexUniformization.ElimBound
import P.EffectiveAbelianVarieties.EtaleCoordinates.EtaleCoordinates
import P.EffectiveAbelianVarieties.EtaleCoordinates.MatrixFrameCondition

namespace ThetaConstants.subgroupRingAut

open TotalDegreeMatrixCondition
open AlgebraicNumberSetting AllData Filter Topology Matrix CategoryTheory AlgebraicGeometry

theorem hIdentity_2 {K : snocLast} {A : OverSpecGrpGaloisData K} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
    {i : K →+* R} {i' : K →+* R'} {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''}
    (w : ψ'.comp ψ = χ) (h : ψ.comp i = i') (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'') (P : Pt A i) :
    Pt.map A ψ' h' (Pt.map A ψ h P) = Pt.map A χ h'' P := by
  subst w
  apply Pt.ext
  show CategoryTheory.CategoryStruct.comp (specMapImpl ψ')
    (CategoryTheory.CategoryStruct.comp (specMapImpl ψ) P.xIdentity_2) = _
  rw [← CategoryTheory.Category.assoc, MvPolynomialAlgebraicNumbers.specMapIdentity_2]
  rfl

variable {K : snocLast} {A : OverSpecGrpGaloisData K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits MulLeProductMapTheory OpenPartialHomeomorphClosedPointTheory TensorProduct hSubmoduleZModEqLeAddLeft
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem existsMatrixDim {F : snocLast} {B : OverSpecGrpGaloisData F} {φ : AllData.MatrixMvPolynomialMatrixZeroLocus A →+ AllData.MatrixMvPolynomialMatrixZeroLocus B} (h : CommuteSubmoduleCompletionData φ) (a : EtaleCoordinates A) (b : EtaleCoordinates B) :
    ∃ J : Matrix (Fin (dim B)) (Fin (dim A)) AlgebraicNumbers, ∀ (e : AlgebraicNumbers →+* ℂ) σ σ' (p : e.comp (algebraMap K AlgebraicNumbers) = σ)
      (p' : e.comp (algebraMap F AlgebraicNumbers) = σ') (u : _ →+ Pt A σ) (v : _ →+ Pt B σ'), OpensSurjSurjectiveData a.t u → OpensSurjSurjectiveData b.t v →
        ∀ z, R1Impl.ext h e p p' (u z) = v (J.map e *ᵥ z) := by
  obtain ⟨C⟩ := dimInProof_13 A
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  let e₀ : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨u₀, minimalPeriodInProof⟩ := a.exp (e₀.comp (algebraMap K AlgebraicNumbers))
  obtain ⟨v₀, hv₀⟩ := b.exp (e₀.comp (algebraMap F AlgebraicNumbers))
  obtain ⟨c, hc⟩ := C.arithmeticEqMvPolynomial (C.xIdentityIffAevalIdentity.1 (u₀.map_zero ▸ minimalPeriodInProof.mem)) a.t
  let j : Spec (.of (C.S ⊗[K] AlgebraicNumbers)) ⟶ R1Impl.grpOver A := pullback.lift
    (aevalIdentity_2 (includeLeft (R := K) (S := K) (B := AlgebraicNumbers)).toRingHom ≫ natDegreeEqQ C.θ)
    (aevalIdentity_2 (includeRight (R := K) (A := C.S)).toRingHom) (by
      rw [Category.assoc, show natDegreeEqQ C.θ ≫ A.X.hom = aevalIdentity_2 (algebraMap K C.S) from Over.w C.θ,
        ← aevalIdentityIdentity_19, ← aevalIdentityIdentity_19]
      exact congrArg aevalIdentity_2 (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap))
  have key : ∀ {Ω : Type} [CommRing Ω] (e : AlgebraicNumbers →+* Ω) (P : Pt A (e.comp (algebraMap K AlgebraicNumbers)))
      (w : C.S ⊗[K] AlgebraicNumbers →+* Ω) (z : C.S →+* Ω), (∀ r, w (r ⊗ₜ 1) = z r) → (∀ q, w (1 ⊗ₜ q) = e q) →
      P.xIdentity_2 = aevalIdentity_2 z ≫ natDegreeEqQ C.θ → (R1Impl.ext h e rfl rfl P).xIdentity_2 = aevalIdentity_2 w ≫ j ≫ R1Impl.xIdentity_2 h := by
    intro Ω _ e P w z h1 h2 h3
    rw [← Category.assoc]
    refine congrArg (· ≫ R1Impl.xIdentity_2 h) (pullback.hom_ext ?_ ?_)
    · rw [R1Impl.pullbackEqXIdentity, Category.assoc, pullback.lift_fst, ← Category.assoc, ← aevalIdentityIdentity_19, h3]
      exact congrArg (aevalIdentity_2 · ≫ _) (RingHom.ext h1).symm
    · rw [R1Impl.pullbackEqSpecMap, Category.assoc, pullback.lift_snd, ← aevalIdentityIdentity_19]
      exact congrArg aevalIdentity_2 (RingHom.ext h2).symm
  have h0 : ⊤ ≤ (aevalIdentity_2 (productMap ((Algebra.ofId K AlgebraicNumbers).comp C.o) (AlgHom.id K AlgebraicNumbers)).toRingHom ≫
      j ≫ R1Impl.xIdentity_2 h) ⁻¹ᵁ b.U := by
    rw [← key (RingHom.id AlgebraicNumbers) 0 _ ((Algebra.ofId K AlgebraicNumbers).comp C.o).toRingHom (by simp) (by simp)
      (congrArg natDegreeEqQ C.ackMembershipEqExp), map_zero]
    have := hv₀.mem
    rw [map_zero, ← (Pt.map B e₀ rfl).map_zero] at this
    intro x _
    rw [Subsingleton.elim x (aevalIdentity_2 e₀ (IsLocalRing.closedPoint ℂ))]
    exact this (Set.mem_univ _)
  choose c' hc' using fun i =>
    ringHomBound_2 (productMapOfId C.o fun a => algebraMapGt_14 (n := dim A) C.o.toRingHom a 0) _ h0 (b.t i)
  refine ⟨of c' * c⁻¹.map (algebraMap K AlgebraicNumbers), ?_⟩
  rintro e _ _ rfl rfl u v hu hvImpl z
  obtain ⟨L, M, l1, l2Impl, expLeNorm⟩ := hc _ _ u (mapZeroMemNhds hu)
  obtain rfl := hu.deriv.unique l2Impl
  obtain ⟨-, c2⟩ := isUnitIdentity expLeNorm
  obtain ⟨Z, z0, z1Impl, z2Impl, powMemAddSubmonoid⟩ := C.toRingHomIdentity_5 (mapZeroMemNhds hu)
  obtain ⟨Y, y1Impl, y2⟩ : ∃ Y : _ → C.S ⊗[K] AlgebraicNumbers →+* ℂ, (∀ x r, Y x (r ⊗ₜ 1) = Z x r) ∧
      ∀ x q, Y x (1 ⊗ₜ q) = e q :=
    letI := (e.comp (algebraMap K AlgebraicNumbers)).toAlgebra
    ⟨fun x => (productMap ⟨Z x, z1Impl x⟩ ⟨e, fun _ => rfl⟩).toRingHom, by simp, by simp⟩
  have hRLeY : ∀ x r q, Y x (r ⊗ₜ q) = Z x r * e q := fun x r q => by
    rw [← y1Impl, ← y2 x, ← map_mul]
    simp
  have maxInProof : ∀ a, DifferentiableAt ℂ (fun x => Y x a) 0 := fun a => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa only [hRLeY] using (z2Impl a).mul_const _
    | add a b h k => simpa only [map_add] using h.fun_add k
  have y0Impl : Y 0 = e.comp (productMap ((Algebra.ofId K AlgebraicNumbers).comp C.o) (AlgHom.id K AlgebraicNumbers)).toRingHom :=
    RingHom.ext fun a => by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [hRLeY, z0]
      | add a b h k => simp only [map_add, h, k]
  have ofRealInv : ∀ᶠ x in 𝓝 0, (((R1Impl.ext h e rfl rfl).comp u) x).xIdentity_2 = aevalIdentity_2 (Y x) ≫ j ≫ R1Impl.xIdentity_2 h :=
    powMemAddSubmonoid.mono fun x hx => key e _ _ _ (y1Impl x) (y2 x) hx
  have hw : OpensDifferentiableAtToMulData ((R1Impl.ext h e rfl rfl).comp u) := ⟨map_zero _, fun W s hs => by
    obtain ⟨k1Impl, k2Impl⟩ := topLeAevalIdentity _ maxInProof (ofRealInv.self_of_nhds ▸ hs) s
    exact ⟨(k1Impl.and ofRealInv).mono fun x hx => hx.2 ▸ hx.1,
      k2Impl.congr_of_eventuallyEq (ofRealInv.mono fun x hx => congrArg (ev · W s) hx)⟩⟩
  have d := hasFDerivAt_pi.2 fun i => (hw.differentiableAtGtTop _ (b.t i) (by
    rw [map_zero, ← v.map_zero]; exact hvImpl.mem)).2.hasFDerivAt
  refine ((hSubmoduleZModEqLeAddLeft.rangeEqIdeal hvImpl).2.2 _ _ _ hw d z).trans (congrArg v (funext fun i => ?_))
  have k : ∀ l, fderiv ℂ (fun x => Z x (C.t l)) 0 z = L z l := fun l => by
    rw [((hasFDerivAt_pi'.1 l1 l).congr_of_eventuallyEq
      (powMemAddSubmonoid.mono fun x hx => by simp only [hx, C.renameEqAeval])).fderiv]
    rfl
  rw [ContinuousLinearMap.pi_apply, EventuallyEq.fderiv_eq
    (ofRealInv.mono fun x hx => congrArg (ev · b.U (b.t i)) hx), hc' i e _ Y y0Impl y2 maxInProof, Matrix.map_mul,
    ← mulVec_mulVec, Matrix.map_map, ← RingHom.coe_comp, ← c2]
  simp [mulVec, dotProduct, y1Impl, ← k, Et.t]

theorem lEqZero {I I' H H' : Type} [Fintype I] [Fintype I'] [AddCommGroup H] [AddCommGroup H']
    {u : (I → ℂ) →+ H} {u' : (I' → ℂ) →+ H'} (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (d : DiffNegOneZsmulTheory.MatrixFrameCondition u')
    {L : (I → ℂ) →ₗ[ℂ] I' → ℂ} (h : ∀ x, IsOfFinAddOrder (u x) → u' (L x) = 0) : L = 0 := by
  have k : ∀ l ∈ u.ker, L l = 0 := fun l m => by
    by_contra c
    have t : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹ • L l) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const (L l),
        .of_forall fun n => smul_ne_zero (inv_ne_zero (Nat.cast_add_one_ne_zero n)) c⟩
    obtain ⟨n, hn⟩ := (t.eventually d).exists
    rw [← map_smul] at hn
    refine hn (h _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n + 1, n.succ_pos, ?_⟩))
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_succ, smul_inv_smul₀ (Nat.cast_add_one_ne_zero n)]
    exact m
  have : Submodule.span ℝ (u.ker : Set (I → ℂ)) ≤ (LinearMap.ker L).restrictScalars ℝ := Submodule.span_le.2 k
  exact LinearMap.ext fun x => this (s.ge Submodule.mem_top)

end ThetaConstants.subgroupRingAut
