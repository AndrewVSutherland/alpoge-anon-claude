import P.SpecialClosureComplexity.AlgebraicDependenceBounds.FinrankLeNcard
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.MulNonsingInvCastDet
import P.PureShimuraVarieties.HermitianSymmetricDomains.LogDetEqMax
import P.PureShimuraVarieties.GaloisActionOnPoints.TransitionMap2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.AlgebraicCoordinates.SubmoduleMatrixCondition
open Matrix MvPolynomial Module PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AutomorphicForms.P PureShimura.InvariantKernel.onePoint_31
open PureShimura.HeckeWronskians.P (algebraicNumbersIffIsAlgebraic)
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (AlgebraicNumbersImpl ClosedConditionDimCondition_2)
open W (aevalIff_2 finrankIdentity RankMatrixCondition ZsImpl MvPolynomialAnalyticOnNhdCondition)
variable {D D' : Dt} {C : D.BaseBaseIsAlgebraicYData} {C' : D'.BaseBaseIsAlgebraicYData} {M M' r r' q L : ℕ} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {z' : MatrixMvPolynomialCondition D'.n ℝ → Fin r' → ℂ}
  {σ : ℂ ≃+* ℂ} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {α' : Matrix (Fin D.n) (Fin D'.n) ℚ}

variable (C M z) in
structure Eqv : Prop where
  pos : 0 < M ∧ 3 ∣ M
  ne : ∀ y ∈ D.X, z y ≠ 0
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, IdealIndRenameBindData (z y) (z y') → ∃ γ ∈ D.subMembership M, y' = arithmeticAction γ y
  eqv : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ AlgebraicNumbersImpl, σ a = a) → ∀ y y', ClosedConditionDimCondition_2 D.X (C.θ M) σ y y' → IdealIndRenameBindData (fun i => σ (z y i)) (z y')
theorem baseMvPolynomialEq (s : ∀ a ∈ AlgebraicNumbersImpl, σ a = a) (p : 0 < M) (d : 3 ∣ M) : σ (C.ζ M) = C.ζ M := s _ (algebraicNumbersIffIsAlgebraic.2 (C.base M p d).2)
theorem mapDomainEqDegree {κ : Type} [Fintype κ] {u u' : κ → ℂ} (h : IdealIndRenameBindData (fun i => σ (u i)) u') : ∃ t : ℂ, t ≠ 0 ∧ ∀ n (Q : MvPolynomial κ ℂ),
    Q.IsHomogeneous n → eval u' Q = t ^ n * σ (eval u (map σ.symm.toRingHom Q)) := by
  obtain ⟨t, t0, rfl⟩ := h
  refine ⟨t, t0, fun n Q h => (RelAevalAllRelData.mvPolynomialIdentity_2 h _ _).trans (congrArg _ (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := eval fun i => σ (u i))
    (g := σ.toRingHom.comp ((eval u).comp (map σ.symm.toRingHom))) (fun a => by simp) fun i => by simp) Q))⟩
theorem eqvInProof_5 (colIdentity : ElimMvPolynomialCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) {w Δ : ℕ} (E : RankMatrixCondition D M w z Δ) (Z : ZsImpl D M w (C.θ M) z) : Eqv C M z := by
  obtain ⟨-, p, d, -⟩ := E.pos
  obtain ⟨c, -⟩ := addBound_2 D
  obtain ⟨⟨β, hβ⟩, -⟩ := colIdentity D
  have instMaxInProof_2 : ∀ y ∈ D.X, z y ≠ 0 := fun y hy n => let ⟨J, hJImpl⟩ := E.imm β hβ y hy
    hJImpl (det_eq_zero_of_column_eq_zero 0 fun j => congrFun n (J j))
  refine ⟨⟨p, d⟩, instMaxInProof_2, E.sep, fun σ s y y' h => ?_⟩
  obtain ⟨-, -, e, P, p1, ⟨x₀, x0, a, n0⟩, p2⟩ := Z
  obtain ⟨k, mvPolynomialInProof, wt⟩ := (C.base M p d).1.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero mvPolynomialInProof.ne'
  choose R r1 r2 using fun i j => (wt w _).1 ((by ring : w + w * k = (k + 1) * w) ▸ subringGtMul (E.isHomogeneousIdentity i) (subringGtPow (E.isHomogeneousIdentity j) k))
  have algebraMapIdentity_5 : ∀ {n} {Q : MvPolynomial _ ℂ}, Q.IsHomogeneous n → D.subringInProof_4 M ((k + 1) * n) fun x => eval (C.θ M x) Q :=
    fun h => (wt _ _).2 ⟨_, h, fun _ _ => rfl⟩
  have pf : ∀ i, map σ.symm.toRingHom (P i) = P i := fun i => MvPolynomial.ext _ _ fun μ =>
    (coeff_map _ _ _).trans (σ.symm_apply_eq.2 (s _ (algebraicNumbersIffIsAlgebraic.2 ((p1 i).2 μ))).symm)
  obtain ⟨j, n⟩ := Function.ne_iff.1 (instMaxInProof_2 y' h.2.1)
  refine lamInProof_9 (fun o => instMaxInProof_2 y h.1 (_root_.funext fun i => σ.map_eq_zero_iff.1 (congrFun o i))) (instMaxInProof_2 y' h.2.1) fun i l => ?_
  have key := congrArg σ (vanishingIdealEqIdeal_2 c (subringGtMul (E.isHomogeneousIdentity i) (algebraMapIdentity_5 ((r1 l j).map σ.symm.toRingHom))).1.1
    (subringGtMul (E.isHomogeneousIdentity l) (algebraMapIdentity_5 ((r1 i j).map σ.symm.toRingHom))).1.1 (algebraMapIdentity_5 (p1 a).1).1.1 (fun x hx => mul_eq_mul_right_iff.2
      (or_iff_not_imp_right.2 fun n1 => ?_)) ⟨x₀, x0, n0⟩ y h.1)
  · obtain ⟨t, t0, ht⟩ := mapDomainEqDegree h.2.2
    have a1 := (r2 l j y' h.2.1).trans (ht _ _ (r1 l j))
    have a2 := (r2 i j y' h.2.1).trans (ht _ _ (r1 i j))
    rw [map_mul, map_mul] at key
    exact mul_right_cancel₀ (pow_ne_zero k n) (by linear_combination σ (z y i) * a1 - σ (z y l) * a2 + t ^ w * key)
  obtain ⟨e1, e2⟩ := C.ex M σ p d (baseMvPolynomialEq s p d)
  obtain ⟨x', u, m, g⟩ := e1 x hx
  obtain ⟨-, hx', h'⟩ := e2 _ _ _ m g
  obtain ⟨t, t0, ht⟩ := mapDomainEqDegree h'
  obtain ⟨v, hvImpl⟩ := p2 x hx
  obtain ⟨v', hv'⟩ := p2 x' hx'
  have b : ∀ i, v' * z x' i = t ^ e * (σ v * σ (z x i)) := fun i => (congrFun hv' i).symm.trans ((ht _ _ (p1 i).1).trans (by
    rw [pf, ← map_mul]; exact congrArg (fun o => t ^ e * σ o) (congrFun hvImpl i)))
  have v0 : σ v ≠ 0 := σ.map_ne_zero_iff.2 (left_ne_zero_of_mul ((congrFun hvImpl a).symm.trans_ne n1))
  have a1 := (r2 l j x' hx').trans (ht _ _ (r1 l j))
  have a2 := (r2 i j x' hx').trans (ht _ _ (r1 i j))
  have a3 : σ (z x i) * z x' l = σ (z x l) * z x' i := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero e t0) v0) (by
    linear_combination z x' i * b l - z x' l * b i)
  refine σ.injective (mul_left_cancel₀ (pow_ne_zero w t0) ?_)
  rw [map_mul, map_mul]
  linear_combination σ (z x l) * a2 - σ (z x i) * a1 + z x' j ^ k * a3

variable (fn : YUCondition) (b : valuationSubringTotalDegree D D' α α' q) (E : Eqv C M z) (E' : Eqv C' M' z') (hLNonneg : 0 < L) (d : M ∣ L) (d' : q * M' ∣ L)
include fn b E E' hLNonneg d d'
theorem both (s : ∀ a ∈ AlgebraicNumbersImpl, σ a = a) {y y' u} (m : C.SrcTgtCoreConditionToRData σ y y' u) (g : expSym L (u L) 1) :
    IdealIndRenameBindData (fun i => σ (z y i)) (z y') ∧ IdealIndRenameBindData (fun i => σ (z' (aevalIff_2 α y) i)) (z' (aevalIff_2 α y')) :=
  ⟨E.eqv σ s _ _ ((C.ex M σ E.pos.1 E.pos.2 (baseMvPolynomialEq s E.pos.1 E.pos.2)).2 _ _ _ m
    (expSym_2 ((C.wf _ _ _ _ m).2.2.2.1 M L hLNonneg d) (expSym_4 d g))),
      E'.eqv σ s _ _ (move fn b C' E'.pos.1 E'.pos.2 hLNonneg d' (baseMvPolynomialEq s E'.pos.1 E'.pos.2) m g)⟩
theorem finiteDimensionalLeToSubfield (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (c2 : F.C2Impl) {y} (hy : y ∈ D.X) : ∃ K : IntermediateField (finrankIdentity (z y)) ℂ, FiniteDimensional (finrankIdentity (z y)) K ∧
    IsGalois (finrankIdentity (z y)) K ∧ finrank (finrankIdentity (z y)) K ∣ Nat.card (FlipCondition D.n (ZMod L))ˣ ∧ finrankIdentity (z' (aevalIff_2 α y)) ≤ K.toSubfield := by
  have : NeZero L := ⟨hLNonneg.ne'⟩
  have := (finrankLeNcard D.n (L := L)).1
  have d3 := E.pos.2.trans d
  have s : ∀ σ : ℂ ≃ₐ[finrankIdentity (z y)] ℂ, ∀ a ∈ AlgebraicNumbersImpl, σ.toRingEquiv a = a := fun σ a h => σ.commutes ⟨a, (le_sup_left : AlgebraicNumbersImpl ≤ finrankIdentity (z y)) h⟩
  have ex : ∀ σ : ℂ ≃ₐ[finrankIdentity (z y)] ℂ, ∃ v, C.SrcTgtCoreConditionToRData σ.toRingEquiv y y v := fun σ => by
    obtain ⟨y', u, m, g⟩ := (C.ex L _ hLNonneg d3 (baseMvPolynomialEq (s σ) hLNonneg d3)).1 y hy
    obtain ⟨t, -, ht⟩ := (both fn b E E' hLNonneg d d' (s σ) m g).1
    obtain ⟨j, n⟩ := Function.ne_iff.1 (E.ne y hy)
    have hy' := (C.wf _ _ _ _ m).2.1
    have k : ∀ i, z y' i = t * (z y i / z y j * σ (z y j)) := fun i => (congrFun ht i).trans (congrArg (t * ·) (by
      rw [← show σ (z y i / z y j) = z y i / z y j from σ.commutes ⟨_, (le_sup_right : _ ≤ finrankIdentity (z y))
        (Subfield.subset_closure ⟨(i, j), rfl⟩)⟩, ← map_mul, div_mul_cancel₀ _ n]
      rfl))
    obtain ⟨γ, g1, rfl⟩ := E.sep y hy y' hy' (lamInProof_9 (E.ne y hy) (E.ne y' hy') fun i l => by rw [k i, k l]; ring)
    have := ((matrixEqZero_4 D (linExpSym C) _ _ _ _ m).2.2.1 γ⁻¹ (inv_mem (subMembershipLePow E.pos.2 g1))).1
    rw [arithmeticActionIdentity_2] at this
    exact ⟨_, this⟩
  choose v hvImpl using ex
  have un : ∀ {σ u u'}, C.SrcTgtCoreConditionToRData σ y y u → C.SrcTgtCoreConditionToRData σ y y u' → expSym L (u' L) (u L) := fun {σ u u'} m m' => by
    obtain ⟨β, b1Impl, b2Impl, b3Impl⟩ := (linExpSym C).valuationStrictBound m (one_mem _) (by rw [AutomorphicForms.P.arithmeticActionEqEval]; exact m')
    obtain rfl := GaloisActionOnPoints.IsPreconnectedConnectedComponentInTheory.vEqAlgebraicIndependent c2 b1Impl hy b2Impl.symm
    simpa only [Units.val_one, mul_one, one_mul] using b3Impl L hLNonneg
  let f : (ℂ ≃ₐ[finrankIdentity (z y)] ℂ) →* FlipCondition D.n (ZMod L) := ⟨⟨fun σ => (Int.castRingHom (ZMod L)).mapMatrix (v σ L), by
    have m := (linExpSym C).one' hy (one_mem _)
    rw [AutomorphicForms.P.arithmeticActionEqEval] at m
    exact (expSymIffCastRingHom_2.1 (un m (hvImpl 1))).trans (map_one _)⟩, fun σ τ => (expSymIffCastRingHom_2.1 (un (C.mul _ _ _ _ _ _ _ (hvImpl τ) (hvImpl σ)) (hvImpl (σ * τ)))).trans (map_mul _ _ _)⟩
  obtain ⟨K, k1Impl, k2Impl, k3, k4⟩ := xMemE a2 (countableFinrankIdentity (z y)) f.toHomUnits
  refine ⟨K, k1Impl, k2Impl, k3, sup_le (fun a h => k4 a fun σ _ => s σ a h) (Subfield.closure_le.2 (Set.range_subset_iff.2 fun p =>
    k4 _ fun σ o => ?_))⟩
  obtain ⟨t, t0, ht⟩ := (both fn b E E' hLNonneg d d' (s σ) (hvImpl σ) (expSymIffCastRingHom_2.2 ((congrArg Units.val o).trans (map_one _).symm))).2
  exact (map_div₀ σ _ _).trans ((mul_div_mul_left _ _ t0).symm.trans (congrArg₂ (· / ·) (congrFun ht p.1) (congrFun ht p.2)).symm)

omit fn b E E' hLNonneg d d' in
theorem totalDegreeEqAeval (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (dq : SiegelModularVarieties.GaloisOrbitLemmas.SubfieldCountableCondition_3) (c2 : F.C2Impl) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) : MvPolynomialSubgroupCondition_22 := fun colIdentity _ _ fn _ S D D' r r' M M' w w' z z' Δ N inlInr_2 E E' Z Z' => by
  replace E := eqvInProof_5 colIdentity addBound_2 E Z
  replace E' := eqvInProof_5 colIdentity addBound_2 E' Z'
  have mvPolynomialInProof : ∀ D : Dt, 0 < (isKillingDistinct D.L ℤ).det.natAbs := fun D =>
    Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (detNeZero (R := ℚ) D.mem)))
  have hLNonneg := mul_pos (mul_pos (mul_pos (mul_pos (pow_pos inlInr_2 2) (mvPolynomialInProof D)) (mvPolynomialInProof D')) E.pos.1) E'.pos.1
  obtain ⟨L, hL⟩ : ∃ L, L = N ^ 2 * (isKillingDistinct D.L ℤ).det.natAbs * (isKillingDistinct D'.L ℤ).det.natAbs * M * M' := ⟨_, rfl⟩
  have d1 : N ^ 2 * (isKillingDistinct D'.L ℤ).det.natAbs * M ∣ L := ⟨(isKillingDistinct D.L ℤ).det.natAbs * M', by rw [hL]; ring⟩
  have d2 : N ^ 2 * (isKillingDistinct D'.L ℤ).det.natAbs * M' ∣ L := ⟨(isKillingDistinct D.L ℤ).det.natAbs * M, by rw [hL]; ring⟩
  have d3 := (dvd_mul_left _ _).trans d1
  have mulLePow := (dvd_mul_left _ _).trans d2
  have valuationIdentity_8 := E.pos.2.trans d3
  rw [← hL] at hLNonneg ⊢
  have : NeZero L := ⟨hLNonneg.ne'⟩
  have := (finrankLeNcard D.n (L := L)).1
  refine ⟨_, Nat.card_pos, (finrankLeNcard D.n).2, fun α I totalDegreeIffEval => ?_⟩
  obtain ⟨α', b⟩ := existsDetNatAbs_3 I totalDegreeIffEval
  have cjImpl : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ AlgebraicNumbersImpl, σ a = a) → ∀ y ∈ D'.X, ∃ y' ∈ D'.X, ∃ t : ℂ, t ≠ 0 ∧ ∀ i j,
      z (aevalIff_2 α y') i * z' y' j = t * σ (z (aevalIff_2 α y) i * z' y j) := fun σ s y hy => by
    obtain ⟨y', u, m, g⟩ := ((S.C D').ex L σ hLNonneg valuationIdentity_8 (baseMvPolynomialEq s hLNonneg valuationIdentity_8)).1 y hy
    obtain ⟨⟨t, t0, ht⟩, t', t1, ht'⟩ := both fn b E' E hLNonneg mulLePow d1 s m g
    exact ⟨y', ((S.C D').wf _ _ _ _ m).2.1, t' * t, mul_ne_zero t1 t0, fun i j => by rw [ht, ht', map_mul, mul_mul_mul_comm t']; rfl⟩
  refine ⟨⟨dq _ _ _ _ AlgebraicNumbersImpl algebraicNumbersCountable.to_subtype fun σ s y hy => ?_, fun y hy _ => ?_⟩, dq _ _ _ _ AlgebraicNumbersImpl algebraicNumbersCountable.to_subtype fun σ s y hy => ?_,
    fun y hy _ => ?_⟩
  · obtain ⟨y', h, t, t0, ht⟩ := cjImpl σ s y hy
    exact ⟨y', hy, h, t, t0, _root_.funext fun p => ht p.1 p.2⟩
  · rw [congrArg (fun n => Nat.card (FlipCondition n (ZMod L))ˣ) I.2.1.symm]
    exact finiteDimensionalLeToSubfield fn b E' E hLNonneg mulLePow d1 a2 c2 hy
  · obtain ⟨y', h, t, t0, ht⟩ := cjImpl σ s y hy
    exact ⟨y', hy, h, t, t0, _root_.funext fun p => (mul_comm _ _).trans ((ht p.2 p.1).trans (congrArg (fun o => t * σ o) (mul_comm _ _)))⟩
  · have := finiteDimensionalLeToSubfield fn b.symm E E' hLNonneg d3 d2 a2 c2 (y := aevalIff_2 α y) (b.hom.1.2 y hy)
    rw [← aevalIffIdentity, b.inv.2, aevalIffEqY_2] at this
    exact this

end PureShimura.AlgebraicCoordinates.SubmoduleMatrixCondition
