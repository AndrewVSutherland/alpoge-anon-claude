import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
import P.TranscendenceValuations.DescentDegreeBounds.PowLePowLeftIterateSuccApply
set_option autoImplicit false

namespace SmallPointsDescent.P
end SmallPointsDescent.P
namespace SmallPointsDescentNumberField.P
open SmallPointsDescent SmallPointsDescent.P
variable [matrixInProof_40]
open MvPolynomial hiding funext
open ValuationHeightToolkit FunctionFieldHeights UniformBoundedness EffectiveElimination Arithmetic.V.EffectiveForm Finset Matrix
noncomputable section
attribute [local irreducible] EffectiveElimination.iteratedTower
variable {M κ δ k j G m g₁ g : ℕ} {U : ℝ} {D : IsSymmSubCondition M κ δ} {R : LowGenExceptionalUncurryData D k j G U} (Γ : subgroupInProof_3 R m g₁ g)
abbrev submoduleMatrix_10 := (Σ a : Fin 2, Fin (Γ.r a) × (Fin (M + 1) → Fin (Γ.E + 1 + a + 1))) ⊕ (Fin (M + 1) × Fin (Γ.r 0)) × Option (Fin (Γ.r 1)) ⊕
  Σ a, (Fin m → Fin (Γ.r a)) × (Fin m → Fin (Γ.r a))
abbrev submoduleMatrix_4 := Option (Σ a, Fin m → Fin (Γ.r a))
abbrev subringInProof_9 := (Fin R.s ⊕ Fin m × Fin (M + 1)) ⊕ submoduleMatrix_10 Γ ⊕ submoduleMatrix_4 Γ
abbrev toLexInProof := Fin (Γ.r 1) ⊕ Fin (M + 1) × Fin (Γ.r 0) ⊕ Σ a, (Fin m → Fin (Γ.r a)) × (Fin m → Fin (Γ.r a))
section
variable {A B : Type} [CommRing A] [CommRing B] (u : subringInProof_9 Γ → A)
def elimInProof_6 (a : Fin 2) (l : Fin (Γ.r a)) (i : Fin m) : A := subringInProof_8 (fun μ => u (.inr (.inl (.inl ⟨a, l, μ⟩)))) fun l => u (.inl (.inr (i, l)))
def submoduleInProof_32 (a : Fin 2) (J : Fin m → Fin (Γ.r a)) : A := ∑ T, u (.inr (.inl (.inr (.inr ⟨a, J, T⟩)))) * ∏ i, elimInProof_6 Γ u a (T i) i
def matrixInProof_7 : Option (toLexInProof Γ) → A
  | none => (∏ w, u (.inr (.inl (.inr (.inl (w, none)))))) * ((∏ a, (of fun i l => elimInProof_6 Γ u a l (Γ.em a i)).det *
      (of fun J J' => u (.inr (.inl (.inr (.inr ⟨a, J, J'⟩))))).det) * ∏ o, u (.inr (.inr o)))
  | some (.inl l) => elimInProof_6 Γ u 1 l Γ.i₀ - u (.inl (.inr (Γ.i₀, (Γ.selImpl l).1))) * elimInProof_6 Γ u 0 (Γ.selImpl l).2 Γ.i₀
  | some (.inr (.inl w)) => u (.inr (.inl (.inr (.inl (w, none))))) * (u (.inl (.inr (Γ.i₀, w.1))) * elimInProof_6 Γ u 0 w.2 Γ.i₀) -
      ∑ l, u (.inr (.inl (.inr (.inl (w, some l))))) * elimInProof_6 Γ u 1 l Γ.i₀
  | some (.inr (.inr t)) => u (.inr (.inr (some ⟨t.1, t.2.1⟩))) * submoduleInProof_32 Γ u t.1 t.2.2 - u (.inr (.inr (some ⟨t.1, t.2.2⟩))) * submoduleInProof_32 Γ u t.1 t.2.1
theorem aevalInProof_19 [Algebra ℤ A] (o) : aeval (R := ℤ) u (matrixInProof_7 Γ X o) = matrixInProof_7 Γ u o := by
  have p : ∀ a l i, aeval (R := ℤ) u (elimInProof_6 Γ X a l i) = elimInProof_6 Γ u a l i := fun a l i =>
    (mapSumMapMulGt_2 (aeval u : MvPolynomial _ ℤ →ₐ[ℤ] A).toRingHom _ _).trans (congrArg₂ subringInProof_8 (funext fun _ => aeval_X u _) (funext fun _ => aeval_X u _))
  have d : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → τ → MvPolynomial (subringInProof_9 Γ) ℤ), aeval u (of f).det = (of fun i l => aeval u (f i l)).det :=
    fun f => AlgHom.map_det _ _
  rcases o with _ | _ | _ | _ <;> simp only [matrixInProof_7, submoduleInProof_32, map_mul, map_sub, map_sum, map_prod, aeval_X, p, d]
end
attribute [local irreducible] BoundedDegreeCondition_3 subringInProof_8 in
theorem matrixInProof_513 (h : M ≤ m) (h' : g₁ ≤ m) (o) : BoundedDegreeCondition_3 12 m (matrixInProof_7 Γ X o) := by
  have l := Γ.le
  have r : ∀ a, Γ.r a ≤ m := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have c : ∀ a n, Fintype.card (Fin m → Fin (Γ.r a)) ≤ T (n + 2) m := fun a n => addBound_67 tSubsetS (tSubsetS (by have := r a; omega))
  have p : ∀ a l i, BoundedDegreeCondition_3 4 m (elimInProof_6 Γ X a l i) := fun a l i => addBoundExacts h (by have := a.2; omega) (fun _ => boundedDegreeMvPolynomial_23 _) fun _ => boundedDegreeMvPolynomial_23 _
  have s : ∀ a J, BoundedDegreeCondition_3 7 m (submoduleInProof_32 Γ X a J) := fun a J => boundedDegreeLeRfl (c a 4) fun T => (boundedDegreeMvPolynomial_23 _).mul (cardMembership_3 tSubsetS fun i => p _ _ _)
  rcases o with _ | _ | _ | _ <;> rw [matrixInProof_7]
  · exact (BoundedDegreeCondition_3.mul (j := 9) (cardMembership_3 (cardLeAdd_3 tSubsetS tSubsetS) fun _ => boundedDegreeMvPolynomial_23 _) (BoundedDegreeCondition_3.mul (cardMembership_3 tSubsetS fun a => (matrixDet_8 (tSubsetS (by have := r a; omega))
      fun _ _ => p _ _ _).mul (matrixDet_8 (c a 2) fun _ _ => boundedDegreeMvPolynomial_23 _)) (cardMembership_3 (cardLeAdd_2 (cardLeAdd_6 fun a => c a 3)) fun _ => boundedDegreeMvPolynomial_23 _))).up
  · exact (BoundedDegreeCondition_3.intermediateFieldGt (j := 5) (p _ _ _).up ((boundedDegreeMvPolynomial_23 _).mul (p _ _ _))).up
  · exact (((boundedDegreeMvPolynomial_23 _).mul ((boundedDegreeMvPolynomial_23 _).mul (p _ _ _))).intermediateFieldGt (boundedDegreeLeRfl tSubsetS fun _ => (boundedDegreeMvPolynomial_23 _).mul (p _ _ _))).up
  · exact (((boundedDegreeMvPolynomial_23 _).mul (s _ _)).intermediateFieldGt ((boundedDegreeMvPolynomial_23 _).mul (s _ _))).up
theorem submoduleInProof_47 {a x : ℕ} (h : a ≤ 9 * x + 999) : T a x ≤ W x := (addBound_131 a x).trans (monotoneNatOfLeSuccAddBoundLe
  ((show a + x + 4 ≤ 10 * (x + 200) by omega).trans (boxInProof (transcendentalAlgebraMap (j := 0) (m := x) tendstoAtTop tendstoAtTop))) 1)
theorem monotoneInProof_12 {x y : ℕ} (h : x ≤ y) : W x ≤ W y := monotoneNatOfLeSuccAddBoundLe (unfoldContainsSpecialLinearLe le_rfl h) 1
theorem xBound_7 (x : ℕ) : x ≤ W x := (xBound_2 0 x).trans (submoduleInProof_47 zero_le)
theorem instConjActToConjAct {h e s t k w m U V : ℝ} (e0 : 0 < e) (l : m ≤ e) (finsuppStrictBound : 0 ≤ w * U) (q : e * h ≤ (s + 1) * e * (s * (k * U)) + m * (w * U) +
    e * ((s + t) * (k * U) + V)) : h ≤ ((s + 1) * s * k + w + (s + t) * k) * U + V :=
  le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right l finsuppStrictBound]) e0

attribute [local irreducible] W EffectiveElimination.T subringInProof_8 affineHeightImpl in
set_option maxHeartbeats 1600000 in
theorem genLow : submoduleMatrixBinaryPolynomial := fun subgroupCondition gen genLowSubgroupCondition cardLeOfAddLeRight M κ δ D k G ok k' j m G₀ U kkImpl mulEqAdd matrixMvPolynomial g0Impl g1 U1Impl low R => by
  have analyticAtInProof := ok.le
  have l1 := R.le
  have l2Impl := (xBound_2 50 j).trans matrixMvPolynomial
  have two := D.two
  obtain ⟨Γ⟩ := gen M κ δ k' j G₀ U D R (by omega) mulEqAdd m matrixMvPolynomial (subgroupCondition M κ δ k' j G₀ U D R (by omega) mulEqAdd)
  obtain ⟨nil, snoc⟩ := genLowSubgroupCondition M κ δ k' j G₀ U D R (by omega) mulEqAdd (W (W m)) g0Impl
  have expLeNorm := Γ.le.trans matrixMvPolynomial
  have r : ∀ a, Γ.r a ≤ m := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have cf : ∀ a n, Fintype.card (Fin m → Fin (Γ.r a)) ≤ T (n + 2) m := fun a n => addBound_67 tSubsetS (tSubsetS (by have := r a; omega))
  have wl : ∀ a n, k' ≤ n → Γ.w a ≤ T 2 n := fun a n h => (Γ.finsuppLeN a).trans (transcendentalAlgebraMap tendstoAtTop ((add_assoc _ _ _).trans_le (addLePow_7 tendstoAtTop tendstoAtTop)))
  obtain ⟨c, φ, H⟩ := cardLeOfAddLeRight Γ.L _ _ (submoduleMatrix_10 Γ) (submoduleMatrix_4 Γ) (toLexInProof Γ) (Fin 2) _ (fun a => Fin m → Fin (Γ.r a)) Γ.n (T (9 * m + 120) m) (δ ^ m) Γ.Dv Γ.v
    (ixImpl R m ∘ Γ.S) (Sum.elim (fun t => Γ.c t.1 t.2.1 t.2.2) (Sum.elim (fun t => Γ.d t.1 t.2) fun t => Γ.C t.1 t.2.1 t.2.2)) Γ.p (matrixInProof_7 Γ X)
    (fun a J => some ⟨a, J⟩) none (fun a => mulEqDiagonal R (Γ.w a) m X) R.b ok.deg Γ.isTranscendenceBasisEqTrdeg Γ.evalEqZero_3
    (boxInProof (addLePow_7 (j := 8) (addLePow_7 (addLePow_7 (sumEqCard_3 (cardLeAdd_6 fun a => cardLeAdd_3 (tSubsetS (by have := r a; omega)) (addBound_67 tSubsetS (tSubsetS (by have := a.2; omega))))
      (sumEqCard_3 (cardLeAdd_3 (cardLeAdd_3 tSubsetS tSubsetS) (cardLeAdd_2 tSubsetS)) (cardLeAdd_6 fun a => cardLeAdd_3 (cf a 0) (cf a 0)))) (cardLeAdd_2 (cardLeAdd_6 fun a => cf a 2))) (powBoundInProof_80 tendstoAtTop tendstoAtTop))
      ((Fin.sum_univ_two _).trans_le (addLePow_7 (addLePow_7 (cf 0 4) (cardLeAdd_3 (cardLeAdd_2 tSubsetS) (addBound_67 tSubsetS tSubsetS))) (addLePow_7 (cf 1 4) (cardLeAdd_3 (cardLeAdd_2 tSubsetS) (addBound_67 tSubsetS tSubsetS)))))))
    (pow_pos (by omega) m) (Sum.rec (fun _ => Γ.deg.1 _ _ _) (Sum.rec (fun _ => Γ.deg.2.1 _ _) fun _ => Γ.deg.2.2.1 _ _ _)) Γ.deg.2.2.2
    (fun o => (matrixInProof_513 Γ (by omega) matrixMvPolynomial o).up) (fun a o => (mvPolynomialInl_3 R (by omega) (by omega) le_rfl le_rfl (boxInProof (wl a m (by omega))) o).up)
    (fun o => by
      rw [aevalInProof_19]
      rcases o with _ | l | w | t <;> simp only [matrixInProof_7, submoduleInProof_32, elimInProof_6, Sum.elim_inl, Sum.elim_inr, ← Γ.hP, sub_eq_zero]
      exacts [iff_of_false (mul_ne_zero (prod_ne_zero_iff.2 fun w _ => (Γ.hd w).1) (mul_ne_zero (prod_ne_zero_iff.2 fun a _ =>
        mul_ne_zero (Γ.ind a) (Γ.det a)) (prod_ne_zero_iff.2 fun o _ => Γ.ne o))) fun h => h rfl, iff_of_true (Γ.hInrIdentity l) nofun,
        iff_of_true (Γ.hd w).2 nofun, iff_of_true (Γ.prop _ _ _) nofun]) (Γ.ne none) fun a J => by
      rw [funext (aevalInProof_5 R (Γ.w a) m Γ.v)]; exact Γ.reg a J
  obtain ⟨u, hu⟩ : ∃ u : (Fin m → Fin (M + 1) → NumberFieldFinrankCarrier) → subringInProof_9 Γ → AlgebraicClosureCarrier, ∀ z, u z =
    Sum.elim (fun l => ((Sum.elim R.b z.uncurry l : NumberFieldFinrankCarrier) : AlgebraicClosureCarrier)) (Sum.elim c (φ z.uncurry)) := ⟨_, fun _ => rfl⟩
  replace H := fun (z : Fin m → Fin (M + 1) → NumberFieldFinrankCarrier) (h : ∀ i, (fun l => (z i l : AlgebraicClosureCarrier)) ∈ D.P (W (W m)) ∧ z i (R.e 0) = 1 ∧
      eval (fun l => (z i l : AlgebraicClosureCarrier)) R.Δ ≠ 0) => H z.uncurry (u z) (hu z) (by
    convert Γ.spec (fun i l => z i l) fun i => ⟨(h i).1.2.1, congrArg Subtype.val (h i).2.1, (h i).2.2⟩ using 1
    rw [hu]; exact funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  simp only [aevalInProof_19, aevalInProof_5] at H
  have k1Impl : (1 : ℝ) ≤ k' := Nat.one_le_cast.2 (by omega)
  have hb : ∀ i, affineHeightImpl ![1, (R.b i : AlgebraicClosureCarrier)] ≤ k' * U := fun i => by
    rw [show ![1, (R.b i : AlgebraicClosureCarrier)] = algebraMap NumberFieldFinrankCarrier AlgebraicClosureCarrier ∘ ![1, R.b i] from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), C.ImpHidingTheory.affineHeightEqLogHeight_2]
    exact R.low i
  have zilberPinkConjectureEqToL : δ ^ m * 1 ≤ W (W m) := ((mul_one _).trans_le ((cMFieldProperties 2 0 ((Le.subInProof_2 tendstoAtTop).pow (Le.subInProof_2 tendstoAtTop)) le_rfl).trans
    (submoduleInProof_47 (x := m) (by omega)))).trans (xBound_7 _)
  have lw : ∀ x ∈ D.P 1, affineHeightImpl x ≤ U := fun x h => one_mulVec x ▸ low x h
  have ww : W (T 9 (T (9 * m + 120) m)) ≤ W (W m) := monotoneInProof_12 ((addBound_16 le_rfl).trans (submoduleInProof_47 (by omega)))
  have H2 := fun z h (e : ¬ Exceptional (W (W m)) (Sum.elim R.b (Function.uncurry z) ∘ ixImpl R m)) => (H z h).2 (k' * U)
    (one_le_mul_of_one_le_of_one_le k1Impl U1Impl)
    (fun ⟨Q, a, b, d⟩ => e (B.LtRootMultiplicityIffIsRootIterateTheory.supportEqAlgebraMap Γ.S Γ.S.injective (fun _ => rfl) ⟨Q, a, C.SumAlgEquivSumAssocTheory.boundedDegree_14 ww b, d⟩)) (by
      rw [hu]
      refine Sum.rec hb fun p => le_trans ?_ (((ModelEmbZetaZetaData.affineHeightBound _ ![R.e 0, p.2]).trans (lw _ (D.normLeSingle (le_trans (Nat.mul_pos (pow_pos (by omega) m) one_pos) zilberPinkConjectureEqToL) (h p.1).1))).trans
        (le_mul_of_one_le_left (by linarith) k1Impl))
      exact le_of_eq (congrArg affineHeightImpl (funext (Fin.forall_fin_two.2 ⟨congrArg Subtype.val (h p.1).2.1.symm, rfl⟩))))
  have isUnitEqMul : ∀ l < m, ∀ x, valuationLtOne R (W (W m)) l x → ∃ H, D.subalgebraMvPolynomial (W (W (W m))) H ∧ ∀ z ∈ D.P (W (W (W m))), eval z H ≠ 0 → valuationLtOne R (W (W m)) (l + 1) (Fin.snoc x z) :=
    fun l q x h => (snoc l x h).imp fun H a => ⟨⟨a.1.1, a.1.2.imp fun e b => ⟨b.1.trans ((addBound_16 (k := 2) (by
      have := (xBound_7 m).trans (xBound_7 _)
      exact addLePow_7 (addLePow_7 tendstoAtTop tendstoAtTop) (transcendentalAlgebraMap tendstoAtTop tendstoAtTop))).trans (submoduleInProof_47 (by omega))), b.2⟩⟩, fun z h => a.2 z (D.normLeSingle (xBound_7 _) h)⟩
  obtain ⟨_, _, z₀, h₀, e₀⟩ : ∃ x, valuationLtOne R (W (W m)) m x := Nat.le_induction (P := fun l _ => l ≤ m → ∃ x, valuationLtOne R (W (W m)) l x)
    (fun _ => ⟨_, nil⟩) (fun l _ i q => (i (by omega)).elim fun x h => (isUnitEqMul l q x h).elim fun H a =>
      (ok.dense H ⟨a.1.1, a.1.2.imp fun e b => ⟨b.1.trans g1, b.2⟩⟩).elim fun z b => ⟨_, a.2 z (D.normLeSingle g1 b.1) b.2⟩) m m.zero_le le_rfl
  replace h₀ := fun i => (h₀ i).2.2
  have n₀ := (H2 z₀ h₀ e₀).1
  simp only [matrixInProof_7, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, forall_const] at n₀
  obtain ⟨P, hP⟩ : ∃ P : ∀ a, Fin (Γ.r a) → subringInProof_4 M AlgebraicClosureCarrier, ∀ a l, P a l = C.vEqZero fun μ => c (.inl ⟨a, l, μ⟩) := ⟨_, fun _ _ => rfl⟩
  have hom : ∀ a l, (P a l).IsHomogeneous (Γ.E + 1 + a) := fun a l => hP a l ▸ isHomogeneousInProof_10 _
  have ev : ∀ z a l i, elimInProof_6 Γ (u z) a l i = aeval (fun l => (z i l : AlgebraicClosureCarrier)) (P a l) := fun z a l i => by rw [hP, aevalEqAlgebraMap_6, hu]; rfl
  have submoduleInProof_54 : ∀ z t, u z (.inr (.inl t)) = c t := fun z t => by rw [hu]; rfl
  have impMulDivCan : ∀ z t, u z (.inl (.inr t)) = z t.1 t.2 := fun z t => by rw [hu]; rfl
  have hx : ∀ i l, (X i * P 0 l).IsHomogeneous (Γ.E + 1 + 1) := fun i l => by
    rw [mul_comm]
    exact (hom 0 l).mul (isHomogeneous_X AlgebraicClosureCarrier i)
  have valuationBound_4 : ∀ Q : subringInProof_4 M AlgebraicClosureCarrier, Q.IsHomogeneous (Γ.E + 1 + 1) → ∀ o, (∀ y : Fin (M + 1) → NumberFieldFinrankCarrier, matrixInProof_7 Γ (u fun _ => y) (some o) =
      aeval (fun l => (y l : AlgebraicClosureCarrier)) Q) → Q ∈ D.I := fun Q q o h => by_contra fun n => by
    obtain ⟨d0, e, d1, d2⟩ := R.off
    obtain ⟨x, a, b⟩ := ok.dense (Q * (R.Δ * X (R.e 0))) ⟨fun t => (D.prime.mem_or_mem t).elim n fun t => (D.prime.mem_or_mem t).elim d0
      fun t => X_ne_zero _ (R.ind (X 0) (by rwa [rename_X])), _, le_trans ((addLePow_7 (j := 0) tendstoAtTop tendstoAtTop).trans ((submoduleInProof_47 (x := m) (by omega)).trans
        ((xBound_7 _).trans (xBound_7 _)))) g1, q.mul (d2.mul (isHomogeneous_X _ _))⟩
    simp only [map_mul, eval_X, mul_ne_zero_iff] at b
    obtain ⟨y, y1Impl, y2, hRLeY⟩ := existsCastDivDivEqInvMul a b.2.2
    rw [hRLeY, KillingFormToSubmoduleCondition.mvPolynomialIdentity_11 q, KillingFormToSubmoduleCondition.mvPolynomialIdentity_11 d2] at b
    exact right_ne_zero_of_mul b.1 ((h y).symm.trans ((H _ fun _ => ⟨D.normLeSingle ((xBound_7 _).trans g1) y2, y1Impl, right_ne_zero_of_mul b.2.1⟩).1 o))
  refine ⟨⟨⟨Γ.E, Γ.r, P, hom, fun a => Fintype.linearIndependent_iff.2 fun t e => congrFun (eq_zero_of_mulVec_eq_zero (n₀.2.1 a).1
    (funext fun i => ?_)), le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun l => Submodule.subset_span ⟨Γ.selImpl l,
      (Ideal.Quotient.eq.2 (valuationBound_4 _ ((hom 1 l).sub (hx _ _)) (.inl l) fun y => by
        simp only [matrixInProof_7, ev, impMulDivCan, map_sub, map_mul, aeval_X])).symm⟩)) (Submodule.span_le.2 (Set.range_subset_iff.2 fun w => ?_)), Γ.pos⟩,
    Γ.le, fun a => of fun J J' => c (.inr (.inr ⟨a, J, J'⟩)), fun a => by simpa only [submoduleInProof_54] using (n₀.2.1 a).2, valuationLtOne R (W (W m)), nil,
    fun l x t t0 ⟨s, z, h, e⟩ => ⟨fun i => t i * s i, z, fun i => ⟨mul_ne_zero (t0 i) (h i).1, by rw [mul_smul, ← (h i).2.1], (h i).2.2⟩, e⟩,
    isUnitEqMul, fun x ⟨s, z, h, e⟩ a => ?_⟩⟩
  · have : aeval (fun l => (z₀ (Γ.em a i) l : AlgebraicClosureCarrier)) (∑ l, t l • P a l) = 0 := (h₀ _).1.2.1 (Ideal.Quotient.eq_zero_iff_mem.1
      ((map_sum (Ideal.Quotient.mkₐ AlgebraicClosureCarrier D.I) _ _).trans e))
    simpa only [map_sum, map_smul, smul_eq_mul, mulVec, dotProduct, of_apply, ev, mul_comm, Pi.zero_apply] using this
  · have := Ideal.Quotient.eq.2 (valuationBound_4 (c (.inr (.inl (w, none))) • (X w.1 * P 0 w.2) - ∑ l, c (.inr (.inl (w, some l))) • P 1 l)
      ((homogeneousSubmodule _ AlgebraicClosureCarrier _).sub_mem (Submodule.smul_mem _ _ (hx _ _)) (Submodule.sum_mem _ fun l _ =>
        Submodule.smul_mem _ _ (hom 1 l))) (.inr (.inl w)) fun y => by
          simp only [matrixInProof_7, ev, impMulDivCan, submoduleInProof_54, map_sub, map_mul, map_sum, map_smul, smul_eq_mul, aeval_X])
    refine (Submodule.smul_mem_iff _ ((submoduleInProof_54 z₀ _).symm.trans_ne (n₀.1 w))).1 ?_
    rw [show c (.inr (.inl (w, none))) • Ideal.Quotient.mk D.I (X w.1 * P 0 w.2) = ∑ l, c (.inr (.inl (w, some l))) •
      Ideal.Quotient.mk D.I (P 1 l) from this.trans (map_sum (Ideal.Quotient.mkₐ AlgebraicClosureCarrier D.I) _ _)]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have h' := fun i => (h i).2.2
  obtain ⟨n, q⟩ := H2 z h' e
  simp only [matrixInProof_7, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, forall_const] at n
  replace q := q a fun O b => by
    choose l p using fun i => valueGroupEqValuation_2 O (z i)
    refine ⟨∏ i, X (.inr (i, l i)) ^ Γ.w a, (valueGroupEqMax R O _ _ _).trans ?_⟩
    rw [max_eq_left (show valueGroupInProof O (Sum.elim R.b z.uncurry ∘ .inl) ≤ 1 from Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (b i)),
      one_pow, one_mul, map_prod, map_prod, ← prod_pow]
    exact prod_congr rfl fun i _ => (congrArg (· ^ _) (mNePolynomial R ok (h' i).1 O b m)).trans (by rw [p, map_pow, aeval_X, map_pow, pow_right_comm]; rfl)
  obtain ⟨t, ht⟩ : ∃ t : AlgebraicClosureCarrier, (of fun J J' => c (.inr (.inr ⟨a, J, J'⟩))) *ᵥ evalEqSum (P a) x = t • fun J => u z (.inr (.inr (some ⟨a, J⟩))) := by
    rcases isEmpty_or_nonempty (Fin m → Fin (Γ.r a)) with _ | ⟨⟨J₀⟩⟩
    · exact ⟨0, Subsingleton.elim _ _⟩
    refine ⟨(∏ i, s i ^ (Γ.E + 1 + a)) * (submoduleInProof_32 Γ (u z) a J₀ / u z (.inr (.inr (some ⟨a, J₀⟩)))), funext fun J => ?_⟩
    have i1Impl : u z (.inr (.inr (some ⟨a, J₀⟩))) * submoduleInProof_32 Γ (u z) a J = u z (.inr (.inr (some ⟨a, J⟩))) * submoduleInProof_32 Γ (u z) a J₀ :=
      sub_eq_zero.1 ((H z h').1 (.inr (.inr ⟨a, J₀, J⟩)))
    show _ = _ * _ * u z (.inr (.inr (some ⟨a, J⟩)))
    rw [mul_assoc, div_mul_eq_mul_div, mul_comm (submoduleInProof_32 Γ _ a J₀), ← i1Impl, mul_div_cancel_left₀ _ (n.2.2 _), submoduleInProof_32, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [mul_left_comm, submoduleInProof_54, ← prod_mul_distrib]
    exact congrArg _ (prod_congr rfl fun i _ => by rw [ev, (h i).2.1]; exact KillingFormToSubmoduleCondition.mvPolynomialIdentity_11 (hom a _) _ _)
  have b1Impl : affineHeightImpl (mulEqDiagonal R (Γ.w a) m (u z ∘ .inl)) ≤ (R.s + 1) * (δ ^ m : ℕ) * (R.s * (k' * U)) + m * (Γ.w a * U) := by
    rw [hu]
    refine (affineHeightBound_2 (fun o : Option (Fin R.s) => o.elim 1 (fun i => (R.b i : AlgebraicClosureCarrier)) ^ ((R.s + 1) * δ ^ m)) fun J : Fin m → Fin (M + 1) =>
      ∏ i, (fun x l => subringInProof_8 ((fun i => (R.b i : AlgebraicClosureCarrier)) ∘ R.f l) x)^[m] (fun l => (z i l : AlgebraicClosureCarrier)) (J i) ^ Γ.w a).trans (add_le_add ?_
        ((affineHeightBound_4 m fun i l => (fun x l => subringInProof_8 ((fun i => (R.b i : AlgebraicClosureCarrier)) ∘ R.f l) x)^[m] (fun l => (z i l : AlgebraicClosureCarrier)) l ^ Γ.w a).trans
          ((sum_le_card_nsmul _ _ (Γ.w a * U) fun i _ => ?_).trans_eq (by rw [card_fin, nsmul_eq_mul]))))
    · rw [affineHeightIdentity_4, Nat.cast_mul, Nat.cast_succ]
      exact mul_le_mul_of_nonneg_left ((affineHeightBound_8 _).trans ((sum_le_card_nsmul _ _ _ fun i _ => hb i).trans_eq
        (by rw [card_fin, nsmul_eq_mul]))) (by positivity)
    · obtain ⟨t, y, p, e⟩ := powIdentity_126 R ok m 1 (D.normLeSingle zilberPinkConjectureEqToL (h' i).1)
      rw [affineHeightIdentity_4, e]
      exact mul_le_mul_of_nonneg_left ((affineHeightBound_6 t y).trans (lw y p)) (Nat.cast_nonneg _)
  rw [Fintype.card_fin] at q
  refine (congrArg affineHeightImpl ht).trans_le ((affineHeightBound_6 _ _).trans (le_trans (le_of_eq (congrArg affineHeightImpl (funext fun J => congrFun (hu z) _))) ((instConjActToConjAct (Nat.cast_pos.2 (pow_pos
    (by omega) m)) (Nat.cast_le.2 (Nat.lt_pow_self two).le) (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (q.trans (add_le_add b1Impl le_rfl))).trans
      (add_le_add (mul_le_mul_of_nonneg_right ?_ (by linarith)) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ww) (zero_le_one.trans matrixInProof_40.one))))))
  exact_mod_cast (addLePow_7 (j := 6) (boxInProof (addLePow_7 (transcendentalAlgebraMap (transcendentalAlgebraMap tendstoAtTop tendstoAtTop) tendstoAtTop) (wl a k' le_rfl))) (transcendentalAlgebraMap tendstoAtTop tendstoAtTop) :
    (R.s + 1) * R.s * k' + Γ.w a + (R.s + 1) * k' ≤ T 7 k')

end
end SmallPointsDescentNumberField.P
