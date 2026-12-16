import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionExplicitCondition
import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation
import P.PureShimuraVarieties.HermitianSymmetricDomains.ScalarColumnImage
import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraBounds.ComplexityPropagation.TocAnd
import P.PureShimuraBounds.CanonicalModels.ArithmeticAction

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace MixedShimuraBounds.H.EquivFinOfCardPosMaxSizeTheory
open Matrix PureShimura PureShimura.L PureShimura.AdelicGaloisAction.LeAddOneMapMonoTheory PureShimuraBounds PureShimuraBounds.K
open SiegelModularVarieties (IdealIndRenameBindData)
variable {D H : Dt} {U : CoeffConstantZeroCondition D.n} {R R' : ℕ}

theorem dimBound_3 (h : mvPowerSeries_3 D R) (l : R ≤ R') : mvPowerSeries_3 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i k m => (h.2.1.2 i k m).trans (Nat.cast_le.2 l)⟩, fun i => AckLeAckLtAckRightTheory.subringMono (h.2.2 i) l⟩
theorem mulEqSubmodule_3 {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : MatrixMvPolynomialCondition D.n ℝ} {W : Set (MatrixMvPolynomialCondition D.n ℝ)} (injectiveIdentity : D.Sub U) (w : W ⊆ D.X)
    (lie : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (coeffIffRange : LinearMap.range φ.mulVecLin = D.aevalEqPolynomial U) (hz : z ∈ submoduleInProof_2 (U ⊓ D.cenImpl U))
    (im : (fun x => matrixInProof_4 φ *ᵥ x + z) '' H.X = W) : ad D.L ℝ z * matrixInProof_4 φ = 0 ∧ ∀ (H' : Dt) β β', H'.Hom H β → H.Hom H' β' → β * β' = 1 →
      PureShimuraBounds.submoduleInProof_31 H' D (φ * β) z ∧ (fun x => matrixInProof_4 (φ * β) *ᵥ x + z) '' H'.X = W := by
  have c : ad D.L ℝ z * matrixInProof_4 φ = 0 := Matrix.ext_of_mulVec_single fun i => by
    have m : matrixInProof_4 φ *ᵥ Pi.single i 1 ∈ submoduleInProof_2 ((⊤ : CoeffConstantZeroCondition H.n).map φ.mulVecLin) := (submoduleIdentity_3 φ).ge ⟨_, yMemSubmodule, rfl⟩
    rw [Submodule.map_top, coeffIffRange] at m
    rw [← mulVec_mulVec, mulVecDotProductEq, zero_mulVec, submoduleIff_4.1 (submoduleIdentity_4.le hz).2 _ (TorCondition.submoduleBound (Submodule.span_le.2 (by
      rintro _ ⟨x, a, x', b, rfl⟩; exact injectiveIdentity x a x' b)) m), neg_zero]
  have le : D.subDep z ≤ U ⊓ D.cenImpl U := sInf_le ⟨fun x a x' b => by rw [cenIff.1 b.2 x a.1]; exact zero_mem _, hz⟩
  refine ⟨c, fun H' β β' h h' e => ?_⟩
  have i : (fun x => matrixInProof_4 (φ * β) *ᵥ x + z) '' H'.X = W := by
    rw [← im]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, m, rfl⟩
      exact ⟨matrixInProof_4 β *ᵥ x, h.2 x m, by simp only [mulIdentity_4, mulVec_mulVec]⟩
    · rintro _ ⟨x, m, rfl⟩
      exact ⟨matrixInProof_4 β' *ᵥ x, h'.2 x m, by simp only [mulVec_mulVec, ← mulIdentity_4, Matrix.mul_assoc, e, Matrix.mul_one]⟩
  refine ⟨⟨fun x => ?_, ⟨by rw [mulIdentity_4, ← Matrix.mul_assoc, c, Matrix.zero_mul], Submodule.span_eq_bot.2 ?_⟩,
    fun x m => w (i.le ⟨x, m, rfl⟩)⟩, i⟩
  · rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc, lie, mulVec_mulVec, Matrix.mul_assoc]
  · rintro _ ⟨x, a, x', b, rfl⟩
    exact cenIff.1 (le b).2 x (le a).1

variable {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (g : submoduleCompletion F)
include g
theorem evalDistinct (nm : ExplicitInequalitiesImpl F S) {α z} (sh : mvPowerSeries_3 H R) (sd : mvPowerSeries_3 D R) (a : subalgebraInProof_3 R α) (b : MvPolynomialMatrixCondition ℝ R z) (m : PureShimuraBounds.submoduleInProof_31 H D α z) :
    ElimCardValuationSubringCondition (F^[9] R) fun p => ∃ x ∈ (fun x => matrixInProof_4 α *ᵥ x + z) '' H.X, IdealIndRenameBindData ((S.C D).θ 3 x) p := by
  have l : subringInProof 3 R := ⟨by decide, dvd_rfl, le_trans (by decide) sd.1⟩
  have : mulIdentity (monoMvPolynomial g sd.1) ((S.C H).r 3) 1 := ⟨(nm.nm H 3 R sh l).r⟩
  have : mulIdentity (monoMvPolynomial g sd.1) ((S.C D).r 3) 1 := ⟨(nm.nm D 3 R sd l).r⟩
  have : mulIdentity (monoMvPolynomial g sd.1) (F R) 1 := ⟨le_rfl⟩
  have := SubringEqvCondition.monoMvPolynomial ForAllDataInProof.intermediateFieldInProof_11 g sd.1
  have d := nm.grImpl H D α z 3 3 R sh sd l l a b m
  have e (p) : (∃ x ∈ (fun x => matrixInProof_4 α *ᵥ x + z) '' H.X, IdealIndRenameBindData ((S.C D).θ 3 x) p) ↔
      ∃ q, MatrixCardCondition H.X ((S.C H).θ 3) (fun y => (S.C D).θ 3 (matrixInProof_4 α *ᵥ y + z)) (q, p) :=
    ⟨by rintro ⟨_, ⟨x, m, rfl⟩, t, n, rfl⟩; exact ⟨_, x, m, 1, t, one_ne_zero, n, rfl⟩,
      fun ⟨_, x, m, _, t, _, n, e⟩ => ⟨_, ⟨x, m, rfl⟩, t, n, congrArg Prod.snd e⟩⟩
  simp only [e]
  generalize MatrixCardCondition H.X ((S.C H).θ 3) (fun y => (S.C D).θ 3 (matrixInProof_4 α *ᵥ y + z)) = G at d
  exact ((logDet.ex (S := fun _ p q => G (q, p)) (h := (logDet.subringLinearMap (s := monoMvPolynomial g sd.1) d).comp _ (fun p : _ × _ => (p.2, p.1)) _)).up
    (j := 9) (by decide)).h
theorem mvPolynomialEqAeval (differentiableOnGtEval : SiegelSetBounds.IntermediateFieldCountableCondition F) (sd : mvPowerSeries_3 D R) {y n v} (a : D.IntegralIdentityLogCondition U y) (p : D.AddSubmonoidFormIsHomogeneousData U n v) (hn : n ≤ R) (hvImpl : ∀ i j, |v i j| ≤ R) :
    ∃ y', D.IntegralIdentityLogCondition U y' ∧ MvPolynomialMatrixCondition ℝ (F^[10] R) y' := by
  have : Dd (monoMvPolynomial g sd.1) D 0 := ⟨sd⟩
  have : mulIdentity (monoMvPolynomial g sd.1) n 0 := ⟨hn⟩
  have : mulIdentity (monoMvPolynomial g sd.1) (F R) 1 := ⟨le_rfl⟩
  have hh (i j) : mulIdentity (monoMvPolynomial g sd.1) (v i j).natAbs 0 := .mulIdentityNatAbs (hvImpl i j)
  have : logDet intermediateFieldInProof_9 (monoMvPolynomial g sd.1) (fun _ (p : MatrixMvPolynomialCondition D.n ℝ × Unit) => p.1 ∈ D.X) 3 :=
    ((logDet.subringLinearMap (s := monoMvPolynomial g sd.1) (differentiableOnGtEval D R (F R) sd le_rfl).2.1).comp _ (fun p : _ × Unit => p.1) _).up (by decide)
  obtain ⟨y', ⟨m, e⟩, b⟩ := (SiegelSetBounds.ncardBound ((monoMvPolynomial g sd.1).factorialBoundIdentity 9) (subgroupEquivEval (monoMvPolynomial g sd.1) _ 9)
    (S := fun x => x ∈ D.X ∧ v.map (Int.cast : ℤ → ℝ) *ᵥ x = (n : ℝ) • x) (mvPolynomialValuationSubring (monoMvPolynomial g sd.1) 9) ⟨a.1, p3Impl p (submoduleSpanInduction a) a.2.2⟩).1
  exact ⟨y', ⟨m, a.2.1, ((submoduleInProof_2 U).smul_mem_iff (valuationBound_7 p).ne').1 (e ▸ valuationEqOne_3 p y')⟩, fun i => AckLeAckLtAckRightTheory.subringMono (b i)
    ((powBoundInProof_5 g (n := 1) (by decide) _).trans ((monoMvPolynomial g sd.1).succImpl 9).ge)⟩
theorem sMemEval (constantCoeffEqAdd : MatrixRankCondition) (nm : ExplicitInequalitiesImpl F S) (sub : ComplexityBounds.MatrixSubmoduleCondition_4 F) (differentiableOnGtEval : SiegelSetBounds.IntermediateFieldCountableCondition F) (sd : mvPowerSeries_3 D R) {y n v} (a : D.IntegralIdentityLogCondition U y) (p : D.AddSubmonoidFormIsHomogeneousData U n v)
    (hn : n ≤ R) (hvImpl : ∀ i j, |v i j| ≤ R) : ElimCardValuationSubringCondition (F^[29] R) fun z => ∃ x ∈ D.submoduleSubmodule U y, IdealIndRenameBindData ((S.C D).θ 3 x) z := by
  obtain ⟨y', a', b⟩ := mvPolynomialEqAeval g differentiableOnGtEval sd a p hn hvImpl
  rw [show D.submoduleSubmodule U y = D.submoduleSubmodule U y' from Set.ext fun x => and_congr_right fun _ =>
    ((submoduleInProof_2 U).sub_mem_iff_left a.2.2).trans ((submoduleInProof_2 U).sub_mem_iff_left a'.2.2).symm]
  obtain ⟨H, φ, rk, lie, coeffIffRange, z, im⟩ := constantCoeffEqAdd D U y' a'
  obtain ⟨c, k⟩ := mulEqSubmodule_3 (W := D.submoduleSubmodule U y') a.2.1 (fun _ => And.left) lie coeffIffRange z im
  have ssImpl : ComplexityBounds.SubringCoeffCondition R U := idealBound p (submoduleSpanInduction a) fun i => Submodule.subset_span ⟨(p.2 _).1, fun j => by
    rw [zeroLocusGt, show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact AckLeAckLtAckRightTheory.subringInProof_14 (hvImpl j i) (le_trans (by decide) sd.1)⟩
  have u {i j} (l : i ≤ j) : F^[i] R ≤ F^[j] R := (monoMvPolynomial g sd.1).up l
  have s1 := dimBound_3 sd (u (Nat.zero_le 10))
  obtain ⟨H', β, β', φ', i1Impl, i2Impl, e1, -, y0Impl, sh, smImpl, e, -⟩ := sub D H (F^[10] R) φ y' ⟨s1.1, s1.2.1⟩ rk lie
    (coeffIffRange ▸ ComplexityBounds.SubringCoeffCondition.mono (u (i := 2) (by decide)) (ComplexityBounds.MapBindKerTheory.subsetSpanSubmodule g ⟨sd.1, sd.2.1⟩ ssImpl)) (fun i => b (i, ())) c
  rw [← Function.iterate_succ_apply' F] at sh smImpl
  obtain ⟨m, w⟩ := k H' β β' i1Impl.2.2 i2Impl.2.2 e1
  have q : subalgebraInProof_3 (F^[11] R) (φ * β) := e ▸ fun i j => P.algebraMapIff_2 (Int.castRingHom ℚ) (smImpl i j)
  rw [show matrixInProof_4 φ *ᵥ H.y₀ = matrixInProof_4 (φ * β) *ᵥ H'.y₀ by rw [mulIdentity_4, ← mulVec_mulVec, ← y0Impl]; rfl] at m w
  generalize φ * β = α at m w q
  have : Dd (monoMvPolynomial g sd.1) H' 11 := ⟨sh⟩
  have : CsImpl ℝ (monoMvPolynomial g sd.1) y' 10 := ⟨b⟩
  have := CsImpl.sNeMass (s := monoMvPolynomial g sd.1) (j := 11) q
  rw [← w, show 29 = 9 + 20 from rfl, Function.iterate_add_apply]
  exact evalDistinct g nm (dimBound_3 sh (u (by decide))) (dimBound_3 sd (u (Nat.zero_le _))) (fun i j => AckLeAckLtAckRightTheory.subringMono (q i j) (u (by decide)))
    (K.integralBound (monoMvPolynomial g sd.1) 20) m
theorem subMembershipAddBound (lv : PureShimura.F.CanonicalHeightsImpl) (addBound_3 : PureShimura.F.LieSubmoduleCondition) (mulVecLinArithmeticAction : PureShimura.F.SymplecticGroupSubDepCondition) (constantCoeffEqAdd : MatrixRankCondition) (nm : ExplicitInequalitiesImpl F S) (re : PureShimuraBounds.SubmoduleIsHomogeneousCondition F) (sub : ComplexityBounds.MatrixSubmoduleCondition_4 F) (differentiableOnGtEval : SiegelSetBounds.IntermediateFieldCountableCondition F) :
    PolynomialValuationCondition F^[33] S := fun D R sd U y a ⟨n, hn, d⟩ => by
  have u {i j} (l : i ≤ j) : F^[i] R ≤ F^[j] R := (monoMvPolynomial g sd.1).up l
  obtain ⟨γ, hγ, q⟩ := (re D R sd).1 y a.1
  have t {γ} (m : γ ∈ D.subMembership 3) := (((lv D 3).1 γ).1 m).1
  obtain ⟨o, w, -⟩ := TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction (t hγ) (submoduleSpanInduction a)
  obtain ⟨v, p⟩ := ((addBound_3 D _ _ o).2.1 n).1 (TorCondition.mulVecLinInProof (t hγ) d)
  have : mulIdentity (monoMvPolynomial g sd.1) n 0 := ⟨hn⟩
  have : mulIdentity (monoMvPolynomial g sd.1) (F (F R)) 2 := ⟨le_rfl⟩
  have k := sMemEval g constantCoeffEqAdd nm sub differentiableOnGtEval (dimBound_3 sd (u (Nat.zero_le 4))) (y := arithmeticAction γ y) ⟨o.1, o.2.1, (submoduleIdentity_3 _).ge ⟨y, a.2.2,
    congrFun (TorCondition.matrixEqArithmeticAction γ) y⟩⟩ p (hn.trans (u (Nat.zero_le 4))) fun i j =>
      ((re D _ (dimBound_3 sd (u (Nat.zero_le 1)))).2.1 _ _ n v q o p i j).trans (by exact_mod_cast subgroupEquivEval (monoMvPolynomial g sd.1) (F (F R) * n ^ 2) 4)
  rw [← Function.iterate_add_apply, ← w] at k
  suffices i : ∀ z, (∃ x ∈ arithmeticAction γ '' D.submoduleSubmodule U y, IdealIndRenameBindData ((S.C D).θ 3 x) z) ↔ ∃ x ∈ PureShimura.fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U y), IdealIndRenameBindData ((S.C D).θ 3 x) z from
    fun _ _ _ _ e h => (i _).1 (k _ _ _ _ e ((i _).2 h))
  refine fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, m, rfl⟩, r⟩
    exact ⟨_, ⟨γ, hγ, x, m, rfl⟩, r⟩
  · rintro ⟨_, ⟨δ, hδ, x, m, rfl⟩, s, s0, rfl⟩
    obtain ⟨r, tendstoGtAtTop, e⟩ := (((S.C D).base 3 (by decide) dvd_rfl).1.sep _ ((t hγ).2.le ⟨x, m.1, rfl⟩) _ ((t hδ).2.le ⟨x, m.1, rfl⟩)).2
      ⟨δ * γ⁻¹, mul_mem hδ (inv_mem hγ), by rw [← TorCondition.arithmeticActionIdentity, inv_mul_cancel_right]⟩
    exact ⟨_, ⟨x, m, rfl⟩, s * r, mul_ne_zero s0 tendstoGtAtTop, by rw [e, smul_smul]⟩
omit g
theorem addBound_82 (x : MixedShimura.LieCanonicalHeightsAddBoundGraphData) : SubmoduleCompletionExplicitCondition_3 := fun constantCoeffEqAdd _ _ g nm re sub differentiableOnGtEval D R sd U y a d =>
  P.eqvAddSubmonoid (subMembershipAddBound g x.lv x.addBound_3 x.mulVecLinArithmeticAction constantCoeffEqAdd nm re sub differentiableOnGtEval D R sd U y a d) ((monoMvPolynomial g sd.1).up (i := 33) (j := 99))
end MixedShimuraBounds.H.EquivFinOfCardPosMaxSizeTheory
