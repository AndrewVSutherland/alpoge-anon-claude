import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
import P.TranscendenceValuations.DescentDegreeBounds.PowLePowLeftIterateSuccApply
import P.TranscendenceValuations.DescentDegreeBounds.AlgebraicIndependentXRangeSubsetIff
set_option autoImplicit false

namespace SmallPointsDescent.P.OptMemAlgebraicClosureIffTheory
end SmallPointsDescent.P.OptMemAlgebraicClosureIffTheory
namespace SmallPointsDescentNumberField.P.OptMemAlgebraicClosureIffTheory
open SmallPointsDescent SmallPointsDescent.P.OptMemAlgebraicClosureIffTheory
variable [matrixInProof_40]
open MvPolynomial ValuationHeightToolkit FunctionFieldHeights UniformBoundedness EffectiveElimination Arithmetic.V.EffectiveForm Set
open Matrix hiding map map_injective
open Fintype (card)
open EffectiveElimination.B.LtRootMultiplicityIffIsRootIterateTheory (supportEqAlgebraMap)
noncomputable section
attribute [local irreducible] EffectiveElimination.iteratedTower EffectiveElimination.T
variable {Ω L σ τ ι ι' : Type} [Field Ω] [Field L] {g g' n m : ℕ}

theorem natDegreeNeEval [Algebra Ω L] [Fintype ι] {M κ d : ℕ} {I : Ideal (subringInProof_4 M Ω)} (hm : Hom I) (t : Algebra.trdeg Ω (subringInProof_4 M Ω ⧸ I) = (κ + 1 : ℕ))
    (K : IntermediateField Ω L) (p : (I.map (map (algebraMap Ω K))).IsPrime) {z : Fin (M + 1) → L} (h : I ≤ colLeSpan Ω z) {o} (e : z o = 1)
    {f : Fin κ → _} (a : AlgebraicIndependent K (z ∘ f)) {P : ι → subringInProof_4 M Ω} (m : ∀ l, (P l).IsHomogeneous d)
    (i : LinearIndependent Ω fun l => Ideal.Quotient.mk I (P l)) : LinearIndependent K fun l => aeval z (P l) := by
  refine Fintype.linearIndependent_iff.2 fun c u l => (Module.forall_dual_apply_eq_zero_iff Ω _).1 fun φ =>
    Fintype.linearIndependent_iff.1 i (fun l => φ (c l)) ?_ l
  have := (subIff.algebraMapIffProdGt I _).1 (zModIff ((subIff.trdegIdentity_3 I p).symm.trans t) (Ideal.map_le_iff_le_comap (K := RingHom.ker (aeval (R := K) _)).2
    fun Q q => ?_) e a (F := ∑ l, C (c l) * map (algebraMap Ω K) (P l)) (.sum _ _ _ fun l _ => ((m l).map _).C_mul _)
    (by simpa [aeval_map_algebraMap, Algebra.smul_def] using u)) φ
  · rw [show subIff.prodGt φ _ = _ from map_sum (AddMonoidHom.mk' _ (subIff.coeffLeOne φ)) _ _] at this
    refine Eq.trans ?_ ((map_sum _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 this))
    exact Finset.sum_congr rfl fun l _ => congrArg (Ideal.Quotient.mk I) (by
      rw [AddMonoidHom.mk'_apply, subIff.mvPolynomialMemV, subIff.prodGtIdentity_4]; exact smul_eq_C_mul _ _)
  refine (aeval_map_algebraMap K _ Q).trans ?_
  rw [← sum_homogeneousComponent Q, map_sum]
  exact Finset.sum_eq_zero fun j _ => (logHeightLeFinrank (homogeneousComponent_isHomogeneous j Q) _ _).trans (mul_eq_zero_of_left
    ((comp_aeval_apply z (IsScalarTower.toAlgHom Ω L _) _).symm.trans ((congrArg _ (h (hm Q q j))).trans (map_zero _))) _)
theorem zModMatrix [Fintype ι] [Fintype ι'] (e : ι ≃ ι') (O : ValuationSubring L) (s : ι' → L) : valueGroupInProof O (s ∘ e) = valueGroupInProof O s := by
  rw [valueGroupInProof, valueGroupInProof, ← Finset.univ_map_equiv_to_embedding e, Finset.sup_map]; rfl
theorem aevalEqAlgebraMap_22 [Algebra Ω L] {M e : ℕ} {P : subringInProof_4 M Ω} (h : P.IsHomogeneous e) : ∃ α : (Fin (M + 1) → Fin (e + 1)) → _, ∀ x : Fin (M + 1) → L,
    aeval x P = subringInProof_8 (fun μ => algebraMap Ω L (P.coeff (α μ))) x := (vEqZero h).imp fun α u x => by
  rw [← aevalEqAlgebraMap_6]; exact congrArg (aeval x) u.symm
theorem valuationBound_13 [Algebra Ω L] {M e : ℕ} {v : σ ⊕ τ → L} {c : (Fin (M + 1) → Fin (e + 1)) → MvPolynomial σ Ω} (h : ∀ μ, (c μ).totalDegree ≤ g)
    (s : Fin (M + 1) → τ) : RangeIsAlgClosedCondition Ω v (g + e) (subringInProof_8 (fun μ => aeval (v ∘ .inl) (c μ)) fun l => v (.inr (s l))) := by
  unfold subringInProof_8
  refine posDefInProof_2 (s := Finset.univ) fun μ => RangeIsAlgClosedCondition.mul (a := aeval (v ∘ .inl) (c μ))
    ⟨rename Sum.inl (c μ), (totalDegree_rename_le Sum.inl (c μ)).trans (h μ), aeval_rename Sum.inl v (c μ)⟩ ?_
  split_ifs with e
  exacts [(cardNeZero_4 (s := Finset.univ) fun l => totalDegreeXPowTotalDegreeFinset (v := v) (.inr (s l)) (μ l)).up e.le, pderivEqZero_2]
variable [CharZero L] {y : τ → L} {v : σ → L} {a : L}
theorem mvPolynomialAlgebraMap_3 (h : AlgOfSize g y a) : MvPolynomialTotalDegreeCondition_5 ℚ g y a := let ⟨H, b, c, d⟩ := h
  ⟨map (algebraMap ℤ ℚ) H, (map_ne_zero_iff _ (map_injective _ (algebraMap ℤ ℚ).injective_int)).2 b,
    (Finset.sup_mono (support_map_subset _ _)).trans c.1, (aeval_map_algebraMap ℚ _ H).trans d⟩
theorem vanishingIdealIff (i : AlgebraicIndependent ℚ y) (h : AlgOfSize g y a) : IsAlgebraic (Algebra.adjoin ℚ (range y)) a := by_contra fun t =>
  let ⟨H, b, _, d⟩ := mvPolynomialAlgebraMap_3 h; b ((AlgebraicIndependent.option_iff.2 ⟨i, t⟩).eq_zero_of_aeval_eq_zero H d)
variable [Fintype τ] [Fintype σ] [Fintype ι]
theorem fkImpl (h : B.FamImpl g y v) (l : g ≤ g') : AlgebraicIndependentCardCondition ℚ g' y v :=
  ⟨h.1, h.2.1.trans l, fun j => (mvPolynomialAlgebraMap_3 (h.2.2 j)).imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩⟩
theorem evalEqZero_3 (h : B.FamImpl g y v) (l : g ≤ g') (e : ι ≃ τ) : B.FamImpl g' (y ∘ e) v := ⟨h.1.comp e e.injective, by rw [Fintype.card_congr e]; exact h.2.1.trans l,
  fun j => (supportEqAlgebraMap (Option.map e.symm) (Option.map_injective e.symm.injective) (Option.rec rfl (by simp)) (h.2.2 j)).imp fun _ u =>
    ⟨u.1, C.SumAlgEquivSumAssocTheory.boundedDegree_14 l u.2.1, u.2.2⟩⟩
theorem fMemTop_2 (al : CharZeroFamCondition) (h : AlgebraicIndependentCardCondition ℚ g y v) (l : 1 ≤ g) (p : RangeIsAlgClosedCondition ℚ v g a) : MvPolynomialTotalDegreeCondition_5 ℚ (T 8 g) y a := by
  obtain ⟨q, d, rfl⟩ := p
  refine (al ℚ L τ σ g y v h).1 (Polynomial.X - Polynomial.C q) _ ((Polynomial.natDegree_X_sub_C q).trans_le l) (fun j => ?_)
    ((Polynomial.monic_X_sub_C q).map _).ne_zero (by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; exact sub_self _)
  rcases j with _ | _ | j <;> simp [Polynomial.coeff_X, Polynomial.coeff_C, d]
theorem val (al : CharZeroFamCondition) (h : B.FamImpl (T n m) y v) {s : ι → L} (c : card ι ≤ T n m) (p : ∀ i, RangeIsAlgClosedCondition ℚ v (T n m) (s i)) : AlgebraicIndependentCardCondition ℚ (T (n + 9) m) y s :=
  have l : T 8 (T n m) ≤ T (n + 9) m := boxInProof (addBound_16 (k := n) (x := m) le_rfl)
  ⟨h.1, boxInProof (addLePow_7 (le_self_add.trans h.2.1) c), fun i => (fMemTop_2 al (fkImpl h le_rfl) tendstoAtTop (p i)).imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩⟩

theorem _root_.SmallPointsDescentNumberField.P.gen (al : CharZeroFamCondition) (coeffIffRange : IsOfFinAddOrderLinearIndependent) (ke : FinrankSubringCondition) : SubfieldSubringCondition := by
  classical
  rintro M κ δ k j G U D R hk mulEqAdd m hm ⟨A, w, le, finsuppLeN, co, sl, existsNumberFieldFinrank⟩
  obtain ⟨L, _, _, _, _, x, ⟨x1, x2Impl⟩, x0, tb, xa, sp⟩ := R.pts m
  have matrixMvPolynomial := (xBound_2 50 j).trans hm
  have m0 : 65536 ≤ m := (containsSpecialLinear 50 j).trans hm
  have st' := R.le
  have qs : R.q ≤ R.s := by simpa using Fintype.card_le_of_embedding R.S
  have hCardLeOfEmbeddingIdentity : κ ≤ M := by simpa using Fintype.card_le_of_embedding R.e
  have aevalMemSubmodule : ∀ a, A.r a ≤ m := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  let ω := IsScalarTower.toAlgHom ℚ R.Ω L
  let v := Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry
  have ev : ∀ p : MvPolynomial (Fin R.s) ℚ, aeval (v ∘ .inl) p = algebraMap R.Ω L (aeval R.β p) := fun p => (comp_aeval_apply _ ω p).symm
  have eyImpl : v ∘ ixImpl R m = Sum.elim (algebraMap R.Ω L ∘ R.β ∘ R.S) fun p => x p.1 (R.e p.2.succ) := funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have ty : IsTranscendenceBasis ℚ (v ∘ ixImpl R m) := by
    have := (isTranscendenceBasis_equiv (Equiv.sumComm _ _)).2 ((R.evalEqZero_3.1.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a =>
      IntermediateField.isAlgebraic_adjoin_iff.1 (mem_algebraicClosure_iff.1 ((R.top.ge.trans (IntermediateField.adjoin_le_iff
        (T := (algebraicClosure (IntermediateField.adjoin ℚ (range (R.β ∘ R.S))) R.Ω).restrictScalars ℚ).2 (range_subset_iff.2 fun l =>
          mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 (vanishingIdealIff R.evalEqZero_3.1 (R.evalEqZero_3.2.2 l))))))
            IntermediateField.mem_top))⟩).sumElim_comp tb)
    convert this using 1
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have mulIdentity_23 : ∀ i : Fin m, Function.Injective (Sum.map id (Prod.mk i) : Fin R.q ⊕ Fin κ → _) := fun i =>
    Function.injective_id.sumMap (Prod.mk_right_injective i)
  have F : B.FamImpl (T 3 m) (v ∘ ixImpl R m) v := ⟨ty.1, addLePow_7 (sumEqCard_3 tSubsetS (cardLeAdd_3 tSubsetS tSubsetS)) (sumEqCard_3 tSubsetS (cardLeAdd_3 tSubsetS tSubsetS)), fun l => Exists.imp
    (fun _ u => ⟨u.1, C.SumAlgEquivSumAssocTheory.boundedDegree_14 (cardLeMinpoly 3 matrixMvPolynomial) u.2.1, u.2.2⟩) (show AlgOfSize j _ (v l) from l.rec (fun l => supportEqAlgebraMap (Option.map .inl)
      (Option.map_injective Sum.inl_injective) (s := ω ∘ fun o : Option _ => o.elim (R.β l) (R.β ∘ R.S)) (Option.rec rfl fun _ => rfl)
        ((R.evalEqZero_3.2.2 l).imp fun H u => ⟨u.1, u.2.1, (comp_aeval_apply _ (ω.restrictScalars ℤ) H).symm.trans
          ((congrArg _ u.2.2).trans (map_zero _))⟩)) fun p => supportEqAlgebraMap _ (Option.map_injective (mulIdentity_23 p.1))
            (Option.rec rfl (Sum.rec (fun _ => rfl) fun _ => rfl)) (xa p.1 p.2))⟩
  obtain ⟨n, ⟨S⟩⟩ : ∃ n, Nonempty (Fin (n + 1) ≃ Fin R.q ⊕ Fin m × Fin κ) := ⟨_, ⟨(Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos
    (Fintype.card_pos_iff.2 ⟨.inr (⟨0, by omega⟩, ⟨0, D.pos⟩)⟩)).symm).symm⟩⟩
  have mvPowerSeries_4 := (isTranscendenceBasis_equiv S).2 ty
  choose Dv hD using fun a => subIff.existsDerivation_3 mvPowerSeries_4 fun b => if a = b then 1 else 0
  have cr : DerivationIsTranscendenceBasisDual ℚ Dv (v ∘ ixImpl R m ∘ S) := ⟨mvPowerSeries_4, hD⟩
  let P := fun a l i => aeval (x i) (A.P a l)
  have xiImpl : ∀ i l, IsAlgebraic (Algebra.adjoin R.Ω (range fun p : Fin κ => x i (R.e p.succ))) (x i l) := fun i l => by
    refine isAlgebraicAdjoin_15 (k := ℚ) (β := R.β ∘ R.S) (vanishingIdealIff ?_ (xa i l))
    convert ty.1.comp _ (mulIdentity_23 i) using 1
    exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have fr : ∀ a, frameInProof R.Ω fun i l => P a l i := fun a i => (detIdentity_2 tb.1 i).imp fun K h => ⟨fun i' u l => polynomialIdentity_3 (fun l => h.1 i' u _ (xiImpl i' l)) _,
    natDegreeNeEval R.hom R.dim K (R.aMemIntermediateField K) (x1 i).1 (x0 i) (f := fun p => R.e p.succ) h.2 (A.hom a) (A.ind a)⟩
  choose α hα using fun a l => aevalEqAlgebraMap_22 (L := L) (A.hom a l)
  choose c c1 c2 using fun a l μ => co a l (α a l μ)
  have hP : ∀ a l i, P a l i = subringInProof_8 (fun μ => aeval (v ∘ .inl) (c a l μ)) fun l => v (.inr (i, l)) := fun a l i =>
    (hα a l _).trans (congrArg (subringInProof_8 · _) (funext fun μ => (congrArg _ (c2 a l μ)).trans (ev _).symm))
  have pPImpl : ∀ a l i, RangeIsAlgClosedCondition ℚ v (T 1 m) (P a l i) := fun a l i => (hP a l i).symm.subst (motive := RangeIsAlgClosedCondition ℚ v _)
    ((valuationBound_13 (c1 a l) (Prod.mk i)).up (addLePow_7 (j := 0) tendstoAtTop (tendstoAtTop (by have := a.2; omega))))
  have kroneckerMapEqTrace : ∀ {ι ι' V : Type} [Fintype ι] [AddCommGroup V] [Module R.Ω V] (s : ι' → ι → L) (φ : (ι → R.Ω) →ₗ[R.Ω] V), card ι ≤ T 3 m →
      (∀ a l, RangeIsAlgClosedCondition ℚ v (T (4 * m + 55) m) (s a l)) → (∃ u, φ u ≠ 0 ∧ ∀ a, ∑ l, u l • s a l = 0) → ∃ p : ι → MvPolynomial (Fin R.s) ℚ,
        (∀ l, (p l).totalDegree ≤ T (9 * m + 120) m) ∧ φ (fun l => aeval R.β (p l)) ≠ 0 ∧ ∀ a, ∑ l, aeval R.β (p l) • s a l = 0 := by
    intro ι ι' V _ _ _ s φ h p e
    obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := ke ℚ R.Ω L _ _ _ ι ι' V (T (4 * m + 55 + 9) m) R.β R.S (fun p : Fin m × Fin κ => x p.1 (R.e p.2.succ)) s φ R.top
      (fkImpl R.evalEqZero_3 (cardLeMinpoly _ matrixMvPolynomial)) (fun a => by rw [← eyImpl]; exact val al (evalEqZero_3 F (unfoldContainsSpecialLinearLe (by omega) le_rfl) (.refl _)) (boxInProof h) (p a)) e
    choose q q1Impl q2Impl using wittVector
    obtain rfl := funext q2Impl
    exact ⟨q, fun l => boxInProof ((q1Impl l).trans (addBound_16 le_rfl)), u1, primrecGtUnpair⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  choose s₁ s₂ hs using sl
  have hd : ∀ u : Fin (M + 1) × Fin (A.r 0), ∃ d : Option (Fin (A.r 1)) → MvPolynomial (Fin R.s) ℚ, (∀ l, (d l).totalDegree ≤ T (9 * m + 120) m) ∧
      aeval R.β (d none) ≠ 0 ∧ aeval R.β (d none) • (x i₀ u.1 ^ 1 * P 0 u.2 i₀) = ∑ l, aeval R.β (d (some l)) • P 1 l i₀ := fun u => by
    obtain ⟨t, e⟩ := aevalIdentity_224 (x1 i₀).1 (A.mul.ge (Submodule.subset_span ⟨u, rfl⟩))
    exact (kroneckerMapEqTrace (fun (_ : Unit) (o : Option _) => o.elim (x i₀ u.1 ^ 1 * P 0 u.2 i₀) fun l => 0 - P 1 l i₀) (LinearMap.proj none)
      (cardLeAdd_2 (tSubsetS ((aevalMemSubmodule 1).trans le_self_add))) (fun _ => Option.rec (((totalDegreeXPowTotalDegreeFinset (v := v) (.inr (i₀, u.1)) 1).mul (pPImpl 0 u.2 i₀)).up
        (boxInProof (addLePow_7 (j := 1) tendstoAtTop le_rfl))) fun l => (pderivEqZero_2.intermediateFieldGt (pPImpl 1 l i₀)).up (unfoldContainsSpecialLinearLe (by omega) le_rfl))
      ⟨fun o => o.elim 1 t, one_ne_zero, fun _ => (opt _ _).2 ((one_smul _ _).trans e)⟩).imp fun _ h => ⟨h.1, h.2.1, (opt _ _).1 (h.2.2 ())⟩
  choose d d1 d2 d3 using hd
  let t := fun a (J : Fin m → Fin (A.r a)) => ∏ i, P a (J i) i
  have pt : ∀ a J, RangeIsAlgClosedCondition ℚ v (T 2 m) (t a J) := fun a J => (cardNeZero_4 fun i => pPImpl a _ i).up (by simpa using transcendentalAlgebraMap (j := 1) (a := m) tendstoAtTop le_rfl)
  have inlInProof : ∀ i l, x i l ∈ IntermediateField.adjoin R.Ω (range x.uncurry) := fun i l => IntermediateField.subset_adjoin _ _ ⟨(i, l), rfl⟩
  have hη : ∀ a, ∃ C₀ : Matrix _ _ R.Ω, C₀.det ≠ 0 ∧ ∃ η ∈ IntermediateField.adjoin R.Ω (range x.uncurry), η ≠ 0 ∧ ∀ J,
      CoeffEvalCondition Dv (η * ∑ K, C₀ J K • t a K) (δ ^ m) (valueGroupInProof · (mulEqDiagonal R (w a) m v)) := fun a => (existsNumberFieldFinrank a m m).imp fun C₀ h => ⟨h.1, by
    simp only [Algebra.smul_def]
    exact h.2 L n Dv _ x cr ⟨x1, x2Impl⟩ fun i => (S i).rec (motive := fun s => v (ixImpl R m s) ∈ IntermediateField.adjoin R.Ω (range x.uncurry))
      (fun _ => IntermediateField.algebraMap_mem _ _) fun p => inlInProof _ _⟩
  choose C₀ C1 η hOneBound_26 hNormEqBy hMulEqLeMulOfOneLeLeft_3 using hη
  have cs : card (Option (Fin R.s) × (Fin m → Fin (M + 1))) ≤ T 3 m := cardLeAdd_3 (cardLeAdd_2 tSubsetS) (addBound_67 tSubsetS tSubsetS)
  have weightInProof : ∀ a, w a ≤ T 3 m := fun a => (finsuppLeN a).trans (transcendentalAlgebraMap tendstoAtTop (addLePow_7 (addLePow_7 tendstoAtTop tendstoAtTop) tendstoAtTop))
  have fs : ∀ a, AlgebraicIndependentCardCondition ℚ (T (4 * m + 7 + 9) m) ((v ∘ ixImpl R m) ∘ S) (mulEqDiagonal R (w a) m v ∘ (Fintype.equivFin _).symm) := fun a =>
    val al (evalEqZero_3 F (unfoldContainsSpecialLinearLe (by omega) le_rfl) S) ((Fintype.card_fin _).trans_le (boxInProof cs)) fun i =>
      ⟨map (algebraMap ℤ ℚ) (mulEqDiagonal R (w a) m X ((Fintype.equivFin _).symm i)), (Finset.sup_mono (support_map_subset _ _)).trans
        (mvPolynomialInl_3 R (n := m) (by omega) (by omega) le_rfl le_rfl (weightInProof a) _).1, (aeval_map_algebraMap ℚ _ _).trans (aevalInProof_5 R _ _ _ _)⟩
  have hπ : ∃ π : Option (Σ a, Fin m → Fin (A.r a)) → MvPolynomial _ ℚ, (∀ o, (π o).totalDegree ≤ T (4 * m + 54) m) ∧
      aeval v (π none) ≠ 0 ∧ ∀ a J, aeval v (π (some ⟨a, J⟩)) = aeval v (π none) * (η a * ∑ K, C₀ a J K • t a K) :=
    (starIdentity (γ := fun a J => η a * ∑ K, C₀ a J K • t a K) fun a => (coeffIffRange ℚ L n Dv _ cr _ _ _ v _ (fkImpl (evalEqZero_3 F le_rfl S) (unfoldContainsSpecialLinearLe (by omega) le_rfl)) (fs a) (range_comp_subset_range _ _)).imp
      fun q h => ⟨h.1, h.2.1, fun J => h.2.2 _ (aMemAdjoin_3 R.top (mul_mem (hOneBound_26 a) (sum_mem fun K _ => IntermediateField.smul_mem _ (prod_mem fun i _ =>
        polynomialIdentity_3 (inlInProof i) _)))) _ (pow_pos (two_pos.trans_le D.two) m)
          (by simpa only [zModMatrix] using hMulEqLeMulOfOneLeLeft_3 a J)⟩).imp fun _ h => ⟨fun o => boxInProof ((h.1 o).trans (addLePow_7 (addBound_16 le_rfl) (addBound_16 le_rfl))), h.2⟩
  obtain ⟨π, isUnitInProof_122, hAlgebraMapNeZero_2, hVNotMem⟩ := hπ
  have hC : ∀ a, ∃ B : _ → _ → MvPolynomial (Fin R.s) ℚ, (∀ J J', (B J J').totalDegree ≤ T (9 * m + 120) m) ∧
      (of fun J J' => aeval R.β (B J J')).det ≠ 0 ∧ ∀ J J', aeval v (π (some ⟨a, J⟩)) * ∑ K, aeval R.β (B J' K) • t a K =
        aeval v (π (some ⟨a, J'⟩)) * ∑ K, aeval R.β (B J K) • t a K := fun a =>
    have gam_2 : card (Fin m → Fin (A.r a)) ≤ T 2 m := addBound_67 tSubsetS (tSubsetS ((aevalMemSubmodule a).trans le_self_add))
    mvPolynomialIffAeval (Q := fun p : MvPolynomial (Fin R.s) ℚ => p.totalDegree ≤ T (9 * m + 120) m) (π := fun J => aeval v (π (some ⟨a, J⟩))) (t := t a)
      (aeval R.β) (fr a).evalEqSum (C1 a) (mul_ne_zero hAlgebraMapNeZero_2 (hNormEqBy a)) (fun J => (hVNotMem a J).trans (mul_assoc _ _ _).symm) (kroneckerMapEqTrace _ .id (cardLeAdd_3 gam_2 gam_2)
      fun J l => (computableGtZero (fun K => ⟨_, isUnitInProof_122 (some ⟨a, K⟩), rfl⟩) (pt a) J l).up (addLePow_7 le_rfl (unfoldContainsSpecialLinearLe (by omega) le_rfl)))
  choose B b1Impl b2Impl b3Impl using hC
  exact ⟨{
    L := L, v := v, n := n, Dv := Dv, S := S, isTranscendenceBasisEqTrdeg := cr, evalEqZero_3 := evalEqZero_3 F (unfoldContainsSpecialLinearLe (by omega) le_rfl) S, spec := sp, E := A.e, r := A.r, w := w, le := le
    pos := A.ne, finsuppLeN := finsuppLeN, c := c, P := P, hP := hP, i₀ := i₀, selImpl := fun l => (s₁ l, s₂ l), d := d, em := fun a => Fin.castLE (aevalMemSubmodule a)
    hInrIdentity := fun l => (congrArg (aeval (x i₀)) (hs l)).trans ((map_mul _ _ _).trans (congrArg (· * _) (aeval_X _ _)))
    hd := fun u => ⟨(ev _).trans_ne ((_root_.map_ne_zero _).2 (d2 u)), by
      have := d3 u
      rw [pow_one] at this
      simp only [ev, ← Algebra.smul_def]
      exact this⟩
    ind := fun a => ((fr a).intermediateFieldGt (Fin.castLE_injective (aevalMemSubmodule a))).det
    C := B, p := π
    det := fun a => by
      simp only [ev]
      exact ((algebraMap R.Ω L).map_det _).symm.trans_ne ((_root_.map_ne_zero _).2 (b2Impl a))
    ne := Option.rec hAlgebraMapNeZero_2 fun s => (hVNotMem _ _).trans_ne (mul_ne_zero hAlgebraMapNeZero_2 (mul_ne_zero (hNormEqBy _) fun z => C1 _
      (det_eq_zero_of_row_eq_zero s.2 (Fintype.linearIndependent_iff.1 (fr s.1).evalEqSum _ z))))
    prop := fun a J J' => by simpa only [ev, Algebra.smul_def] using b3Impl a J J'
    deg := ⟨fun a l μ => (c1 a l μ).trans (cardLeMinpoly _ hm), d1, b1Impl, fun o => boxInProof (isUnitInProof_122 o)⟩
    reg := fun a J => by rw [hVNotMem, mul_div_cancel_left₀ _ hAlgebraMapNeZero_2]; exact hMulEqLeMulOfOneLeLeft_3 a J }⟩

end
end SmallPointsDescentNumberField.P.OptMemAlgebraicClosureIffTheory
