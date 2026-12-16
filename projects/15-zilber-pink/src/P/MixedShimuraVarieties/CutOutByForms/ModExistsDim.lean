import P.MixedShimuraVarieties.CutOutByForms.ModelClosedConditionCondition
import P.MixedShimuraVarieties.CutOutByForms.CountableCountable
import P.MixedShimuraVarieties.CutOutByForms.NotSubsetUpdate

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.R2Impl
open PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData MvPolynomial
open SiegelModularVarieties.F (isHomogeneousIdentity)
open MixedSiegelBounds (MatrixAttributeFromColsData ZModTailDistSigData)
open PureShimuraBounds (A)

theorem closedInProof_8 {P κ : Type} {Y : Set P} {θ : P → κ → ℂ} {R : ℕ} {𝒢 : Set (MvPolynomial (Fin 0 ⊕ κ) ℤ)} (h : MatrixAttributeFromColsData R 𝒢) :
    SiegelModularVarieties.F.ClosedImpl Y (isHomogeneousIdentity θ) (ZModTailDistSigData Y θ 𝒢 0) := by
  refine ⟨(fun F p => aeval (Sum.elim 0 (θ p)) F) '' 𝒢, Set.forall_mem_image.2 fun F m => ?_,
    Set.ext fun p => and_congr_right' ⟨fun i _ ⟨F, m, e⟩ => (congrFun e p).symm.trans (i F m), fun i F m => i _ ⟨F, m, rfl⟩⟩⟩
  obtain ⟨k, i⟩ := (h F m).2
  rw [show (Sum.elim (fun _ => 0) fun _ => 1 : Fin 0 ⊕ κ → ℕ) = 1 from funext (Sum.rec (·.elim0) fun _ => rfl)] at i
  refine ⟨k, _, ((show F.IsHomogeneous k from i).rename_isHomogeneous (f := Sum.elim Fin.elim0 id)).map (algebraMap ℤ ℂ), fun _ => trivial,
    funext fun p => ?_⟩
  rw [eval_map, eval₂_rename, aeval_def]
  exact congrArg (F.eval₂ _ ·) (funext (Sum.rec (·.elim0) fun _ => rfl))
theorem modExistsDim (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (t : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (am : IsAlgClosedSubmoduleCondition) (fx : SiegelOptimalBounds.subgroupRingAut) (p1 : SiegelModularVarieties.IntegralClosureBounds.colIdentityMemValuationSubring) (finrankEqSubmodule : PureShimuraBounds.U.submoduleBinaryPolynomial) (mapDomainEqDegree : MatrixUnivCondition) (lm : BaseMatrixCondition) (pxImpl : MatrixSubmoduleCondition_12)
    (grpOverEqSpan : hImageDisjoint) (S : EvenAevalIdentityValuationData) (zp : BallCondition S) : MatrixMonotoneCondition S := fun g r M B h => by
  obtain ⟨𝒯, finsuppAntidiagIffDegree⟩ := h.mod
  obtain ⟨b₀, d⟩ := existsDim_4 fx finsuppAntidiagIffDegree (top a t l1 h)
  have k : ∀ j, ∃ setInProof_3 hEqInProof_40, submoduleInProof_12 (B.X r) (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C B.D).θ M)) (subMembershipSubalgebra M ⊥) (submoduleInProof_61 M ⊥) j ((g + r) ^ 2 + B.E.n) setInProof_3 hEqInProof_40 ∧ ∀ R, ∃ c,
      ∀ 𝒢, MatrixAttributeFromColsData R 𝒢 → NcardUnivCondition_2 (MvPolynomialSubgroupCondition_13.pXImpl j (B.X r)) (MvPolynomialSubgroupCondition_13.finrankEqSubmodule (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C B.D).θ M))) setInProof_3 c
        (ZModTailDistSigData (MvPolynomialSubgroupCondition_13.pXImpl j (B.X r)) (MvPolynomialSubgroupCondition_13.finrankEqSubmodule (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C B.D).θ M))) 𝒢 (0 : Fin 0 → ℂ)) := fun j => by
    obtain ⟨E, e, p, -⟩ := finrankEqSubmodule B.D j
    obtain ⟨B', rfl⟩ := am (g * j) E
    obtain ⟨M₀, m0, z⟩ := OptimalSubvarieties.PrimesPminLogPminData.depGt (lm (g * j)) (zp (g * j))
    have m := Nat.mul_pos h.subMembership.1 m0
    have maxLeMaxRightMap := h.subMembership.2.1.mul_right M₀
    obtain ⟨h', z⟩ := z (M * M₀) m (dvd_mul_left _ _)
    replace h' := h' maxLeMaxRightMap (r * j) B' _ _ _ ((S.C B'.D).base _ m maxLeMaxRightMap).1
    obtain ⟨c, hMinpolyIdentityPar, valuationLtOne⟩ := h'.subMembership.2.2.1
    obtain ⟨⟨hBaseInProof_4, minpolyIdentity⟩, -⟩ := a.b.conjInProof_5 _ (r * j) _ c hMinpolyIdentityPar valuationLtOne
    obtain ⟨𝒟, ε, -, q⟩ := MixedSiegelBounds.BaseSubalgebraCondition.matrixGt_7 a.l.extInProof_3 (a.b.extInProof_2 _ _ _ c hMinpolyIdentityPar valuationLtOne) minpolyIdentity
    have u : isHomogeneousIdentity (intermediateFieldIdentity (B := B') 𝒟.θ ((S.C B'.D).θ (M * M₀))) = isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co (M * M₀)) ((S.C B'.D).θ (M * M₀))) :=
      OptimalSubvarieties.matrixInProof_45.formsEqEvalIff (ε.prodCongr (.refl _)) (fun x i => congrArg (· * (S.C B'.D).θ (M * M₀) x.2 i.2) (q x.1 i.1)) _
    replace z : SiegelModularVarieties.F.ClosedConditionCondition_2 (B'.X (r * j)) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ ((S.C B'.D).θ (M * M₀)))) (subMembershipSubalgebra (M * M₀) ⊥) := z (r * j) ⊥ 𝒟 maxLeMaxRightMap B'
    rw [u] at z
    obtain ⟨hModelMod, modelInProof_6⟩ := h'.mod
    obtain ⟨hPartialSups, measurableGtMvPolynomial⟩ := MvPolynomialSubgroupCondition_13.xLePow_6 finsuppAntidiagIffDegree j
    obtain ⟨x1, x2Impl⟩ := pxImpl g r j B B' e p M _ _ _ _ _ (dvd_mul_right M M₀) h h'
    refine ⟨_, _, x1, fun R => ?_⟩
    choose! ω o using fun 𝒢 (i : MatrixAttributeFromColsData R 𝒢) => existsExistsDimImage (subMembershipSubalgebra := SubmoduleSubmoduleRangeCondition e M) fx measurableGtMvPolynomial (((submoduleMatrixBiUnion fx modelInProof_6 z
      ((mapDomainEqDegree g r j B B' e p M _ _ _ _ _ (dvd_mul_right M M₀) h h').1 _ (closedInProof_8 i))).image (totalDegreeIffEval e M)).subset fun W w =>
        (x2Impl _ W (closedInProof_8 i) w).imp fun _ v => ⟨v.1, v.2.symm⟩)
    obtain ⟨s, -, v⟩ := OptimalSubvarieties.matrixInProof_45.box (Fin 0 ⊕ (Fin j → OptimalSubvarieties.elimAddCases g r M × Fin ((S.C B.D).r M))) R
    obtain ⟨c, l⟩ := (s.finite_toSet.finite_subsets.image ω).bddAbove
    exact ⟨c, fun 𝒢 i => monoModel (o 𝒢 i) (l ⟨𝒢, fun F m => v F ⟨(p1 _ F R _ (i F m).1).1, fun μ => by
      exact_mod_cast (p1 _ F R _ (i F m).1).2 μ⟩, rfl⟩)⟩
  choose setInProof_3 hEqInProof_40 k c k' using k
  obtain ⟨b, b1Impl, b2Impl, b3Impl, b4Impl⟩ : ∃ b, PureShimuraBounds.ContainsSpecialLinearImpl b ∧ Fintype.card (OptimalSubvarieties.elimAddCases g r M × Fin ((S.C B.D).r M)) ≤ b ∧ b₀ ≤ b ∧ (g + r) ^ 2 + B.E.n ≤ b :=
    (((Filter.eventually_ge_atTop 65536).and ((Filter.eventually_ge_atTop _).and ((Filter.eventually_ge_atTop _).and
      (Filter.eventually_ge_atTop _))))).exists
  obtain ⟨C, c1, c2⟩ : ∃ C : ℕ → ℕ, Monotone C ∧ ∀ R j, j ≤ R → c j R ≤ C R := ⟨_, (partialSups fun R => partialSups (c · R) R).monotone,
    fun R j l => (le_partialSups_of_le (c · R) l).trans (le_partialSups (fun R => partialSups (c · R) R) R)⟩
  have am : ∀ k, Monotone (A k) := (ack_mono_right 6).iterate
  have f1 : Monotone fun d => A 3 (C (A 3 (d + b)) + d + b) := fun x z l =>
    am 3 (Nat.add_le_add_right (Nat.add_le_add (c1 (am 3 (Nat.add_le_add_right l b))) l) b)
  refine ⟨_, fun x z l => f1.iterate _ (Nat.add_le_add_right l b), traceIdentity_3 fx _ _ _ _ 𝒯 _ b _ finsuppAntidiagIffDegree (top a t l1 h) b1Impl b2Impl (MixedSiegelBounds.A.MvPolynomialUnivCondition.mono d b3Impl) f1
    (fun x => (monotoneIterateOfIdLeLtAckRightLe_2 (by decide) x).trans (am 3 (le_add_self.trans le_self_add))) (grpOverEqSpan _ _ _ _ 𝒯 _ _ b C finsuppAntidiagIffDegree (modMvPolynomial a t l1 h) (submoduleInProof_305 a y t l1 h)
      (fun Z ⟨l, x, n, e⟩ => ⟨l, x, (((l1 g r B).2 l x).1 n).1, e⟩) b1Impl b2Impl c1 fun R j l => ⟨setInProof_3 j, hEqInProof_40 j, ⟨(k j).sub, (k j).logLeFinrank,
        fun Y Z p i1Impl i2Impl T i3Impl i4Impl => ((k j).up Y Z p i1Impl i2Impl T i3Impl i4Impl).imp fun _ v => ⟨v.1, v.2.trans (add_le_add (Nat.cast_le.2 b4Impl) le_rfl)⟩,
          (k j).low⟩, fun 𝒢 i => monoModel (k' j R 𝒢 i) (c2 R j l)⟩)⟩
end MixedShimuraBounds.R2Impl
