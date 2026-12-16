import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas
import P.EffectiveAbelianVarieties.EtaleCoordinates.AlgSmulPointsData
import P.EffectiveAbelianVarieties.EtaleCoordinates.ProductMapOfId
import P.EffectiveAbelianVarieties.EtaleCoordinates.RangeIdentity
import P.EffectiveAbelianVarieties.EtaleCoordinates.MvPolynomialEqAeval
import P.EffectiveAbelianVarieties.EtaleCoordinates.OpensDimCondition
import P.EffectiveAbelianVarieties.EtaleCoordinates.AllData
import P.EffectiveAbelianVarieties.EtaleCoordinates.PullbackAssoc
import P.EffectiveAbelianVarieties.EtaleCoordinates.LEqZero
import P.EffectiveAbelianVarieties.EtaleCoordinates.ExistsSubmoduleDual
import P.EffectiveAbelianVarieties.EtaleCoordinates.IsCompactMemAdd
import P.EffectiveAbelianVarieties.EtaleCoordinates.ExistsMatrix
import P.EffectiveAbelianVarieties.EtaleCoordinates.PIdentity

namespace ThetaConstants.subgroupRingAut

open TotalDegreeMatrixCondition TotalDegreeMatrixCondition.B.G
open AlgebraicNumberSetting AllData Filter Topology Matrix CategoryTheory AlgebraicGeometry
open submoduleInProof_12 (SubmoduleCondition_40)
variable {K : snocLast} {A : OverSpecGrpGaloisData K} {σ : K →+* ℂ} {V : A.X.left.Opens} {I ν ι H H' : Type} [Fintype I]
  [Fintype ν] [Fintype ι] [AddCommGroup H] [AddCommGroup H'] {t : I → Γ(A.X.left, V)}
  {u : (I → ℂ) →+ Pt A σ} {π : (ν → ℂ) →+ H} {π' : (ν → ℂ) →+ H'} {f f' : (ν → ℂ) → ι → ℂ}
  {κ : Pt A σ →+ H} {M : Matrix ν I ℂ}

omit [Fintype ι] in
theorem mulDivMulLeftEq_4 {x y : ι → ℂ} (h : SubmoduleCondition_40 x y) (i j : ι) : x i / x j = y i / y j := by
  obtain ⟨c, c0, rfl⟩ := h
  exact mul_div_mul_left _ _ c0

omit [Fintype ι] in
theorem iffContinuousAt {x y : ι → ℂ} (h : SubmoduleCondition_40 x y) (j : ι) : x j ≠ 0 ↔ y j ≠ 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  simp [c0]

theorem mvPolynomialDistinct_10 (k : OpensSurjSurjectiveData t u) (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (e : DiffNegOneZsmulTheory.RankMatrixCondition π f)
    (l : ∀ x, κ (u x) = π (M *ᵥ x)) : ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧
      ∀ Q : Pt A σ, ⊤ ≤ Q.xIdentity_2 ⁻¹ᵁ V → ∀ w i j, π w = κ Q → f w j ≠ 0 →
        MvPolynomial.eval (fun o => o.elim (f w i / f w j) fun r => ev Q.xIdentity_2 V (t r)) P = 0 := by
  classical
  have zilberPinkConjectureEqToL : Differentiable ℂ fun z : I → ℂ => M *ᵥ z :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).differentiable
  have differentiableOnGtEval : ∀ i, Differentiable ℂ fun z : I → ℂ => f (M *ᵥ z) i := fun i =>
    differentiable_pi.1 (e.diff.comp zilberPinkConjectureEqToL) i
  have analyticAtGtPolynomial : ∀ i a, AnalyticAt ℂ (fun z : I → ℂ => f (M *ᵥ z) i) a := fun i a =>
    ThetaCharacteristics.K.analyticOnNhdInProof isOpen_univ (differentiableOnGtEval i).differentiableOn a trivial
  obtain ⟨C, hC, mapsToIdentity⟩ := isCompactMemAdd s
  have key : ∀ p : ι × ι, ∃ P : MvPolynomial (Option I) ℂ, P ≠ 0 ∧ ∀ z,
      ContinuousAt (fun (z : I → ℂ) (o : Option I) =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r => ev (u z).xIdentity_2 V (t r)) z →
      MvPolynomial.eval (fun o : Option I =>
        o.elim (f (M *ᵥ z) p.1 / f (M *ᵥ z) p.2) fun r => ev (u z).xIdentity_2 V (t r)) P = 0 := fun p => by
    refine existsSubmoduleDual (by simp) (fun o => ?_) hC fun z => ?_
    · cases o with
      | none => exact intermediateFieldGt_4 (analyticAtGtPolynomial p.1) (analyticAtGtPolynomial p.2)
      | some r => exact intermediateFieldGtXIdentity k (t r)
    · obtain ⟨y, hy, m⟩ := mapsToIdentity z
      refine ⟨y, m, fun w => ?_⟩
      have a : u (w + y) = u w := by rw [map_add, (u.mem_ker).1 hy, add_zero]
      have b := (e.inj (M *ᵥ (w + y)) (M *ᵥ w)).2 (by rw [← l, ← l, a])
      simp only [a, mulDivMulLeftEq_4 b]
  choose P P0 hP using key
  refine ⟨∏ p, P p, Finset.prod_ne_zero_iff.2 fun p _ => P0 p, fun Q hQ w i j hw n => ?_⟩
  obtain ⟨z, rfl⟩ := k.surj Q
  have b := (e.inj w (M *ᵥ z)).2 (hw.trans (l z))
  rw [map_prod, mulDivMulLeftEq_4 b]
  refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) (hP (i, j) z (continuousAt_pi.2 fun o => ?_))
  cases o with
  | none => exact (analyticAtGtPolynomial i z).continuousAt.div (analyticAtGtPolynomial j z).continuousAt ((iffContinuousAt b j).1 n)
  | some r => exact ((k.differentiableAtGtTop V (t r)).2.differentiableAt ((k.differentiableAtGtTop V (t r)).1.mem_nhds hQ)).continuousAt

theorem existsMatrix_13 (k : OpensSurjSurjectiveData t u) (s : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) (e : DiffNegOneZsmulTheory.RankMatrixCondition π f)
    (e' : DiffNegOneZsmulTheory.RankMatrixCondition π' f') (l : ∀ x, κ (u x) = π (M *ᵥ x)) {τ : RingAut ℂ} (c : (τ : ℂ →+* ℂ).comp σ = σ)
    {m : H →+ H'} (h : ∀ z z', m (π z) = π' z' → SubmoduleCondition_40 (τ ∘ f z) (f' z')) :
    ∃ M' : Matrix ν I ℂ, ∀ Q x, Pt.map A _ c Q = u x → m (κ Q) = π' (M' *ᵥ x) := by
  obtain ⟨P, P0, hP⟩ := mvPolynomialDistinct_10 k s e l
  have c' : (τ.symm : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun y => by
    have := DFunLike.congr_fun c y
    simp only [RingHom.comp_apply, RingHom.coe_coe] at this ⊢
    exact τ.symm_apply_eq.2 this.symm
  obtain ⟨M', hM⟩ := existsMatrix_20 e' (m.comp (κ.comp ((Pt.map A _ c').comp u)))
    (τ := fun z r => ev (u z).xIdentity_2 V (t r)) (analyticAt_pi_iff.2 fun j =>
      ThetaCharacteristics.K.analyticOnNhdInProof (k.differentiableAtGtTop V (t j)).1 (k.differentiableAtGtTop V (t j)).2 0 k.mem) k.deriv
    (P := MvPolynomial.map (τ : ℂ →+* ℂ) P)
    (fun n => P0 (MvPolynomial.map_injective (τ : ℂ →+* ℂ) τ.injective (n.trans (map_zero _).symm)))
    (mem_of_superset ((k.differentiableAtGtTop V 0).1.mem_nhds k.mem) fun x hx w i j hw n => by
      obtain ⟨a, b⟩ := hSubmoduleZModEqLeAddLeft.depEqEval hx (τ.symm : ℂ →+* ℂ)
      obtain ⟨z, hz⟩ := e.gEqInl (κ (Pt.map A _ c' (u x)))
      have p := h z w (by rw [hz, hw]; rfl)
      have n' : f z j ≠ 0 := fun q => (iffContinuousAt p j).2 n (by simp [q])
      have := congrArg (τ : ℂ →+* ℂ) (hP (Pt.map A _ c' (u x)) a z i j hz n')
      rw [MvPolynomial.map_eval, map_zero] at this
      refine Eq.trans ?_ this
      congr 2
      funext o
      cases o with
      | none => simpa using (mulDivMulLeftEq_4 p i j).symm
      | some r => exact ((congrArg τ (b (t r))).trans (τ.apply_symm_apply _)).symm)
  refine ⟨M', fun Q x hx => ?_⟩
  rw [← hM x]
  have : Pt.map A _ c' (u x) = Q := by
    rw [← hx, hIdentity_2 (χ := RingHom.id ℂ) (by ext; simp) c c' rfl]
    apply Pt.ext
    show Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) ≫ Q.xIdentity_2 = _
    simp
  rw [← this]
  rfl

end ThetaConstants.subgroupRingAut
