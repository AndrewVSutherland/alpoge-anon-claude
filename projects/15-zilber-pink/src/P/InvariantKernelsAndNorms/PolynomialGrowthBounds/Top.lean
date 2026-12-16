import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.AevalEqPolynomial
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe
import P.PureShimuraBounds.EffectiveWitnesses.StarCondition
import P.MixedShimuraVarieties.MixedShimuraBounds.SubmoduleCompletionCondition
import P.PureShimuraBounds.CanonicalModels.ExplicitConstantsFormCondition
import P.PureShimuraBounds.CanonicalModels.LeOfAddLeRightLeOfAddLeLeft

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SizeBounds.MvPolynomialContainsSpecialLinear
open PureShimura Matrix
open PureShimura.W (aevalIff_2 PrimeMatrixCondition IsStarProjectionCondition)
open K (mulIdentity subgroupEquivEval)
open CanonicalModels.MvPolynomialContainsSpecialLinear (linearIndependentGtSubmodule posSep impSubringMono)
variable {D : Dt} {R : ℕ}
theorem detNatAbs (p : 0 < R) (k : |(isKillingDistinct D.L ℤ).det| ≤ R) : PrimeMatrixCondition D D 1 R R :=
  ⟨⟨1, one_pos, p, fun i j => by rw [one_apply]; split_ifs <;> rfl⟩, rank_one.trans (Fintype.card_fin _),
    fun x => by rw [one_mul, mul_one, one_mulVec], fun y m => Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) L.matrixEqOne).trans (one_mulVec y)) m, k,
    fun x _ => Submodule.subset_span ⟨1, x, fun _ => (one_mul _).trans (mul_one _).symm, by rw [one_mulVec, one_mulVec]⟩⟩

variable [Sc] {F : ℕ → ℕ}
variable (F) in
def Top : Prop := ∀ h ≤ 104, ∀ R, ContainsSpecialLinearImpl R → ValuationSubringValuationCondition (mvPolynomialInProof_3 h) R ≤ F R
variable (K : Top F)
include K
theorem subfieldSubmoduleCompletion (h : InvariantKernel.MatrixSubringCondition_2) : MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubmodule_5 F := fun D R s a =>
  ((h D a D.n).matrixAckMembership ⟨submoduleIff_6.2 s, s.2.1.1⟩).imp fun _ u => ⟨le_trans u.1 (K 48 (by omega) R s.1), u.2⟩
theorem subfieldInProof_21 (h : InvariantKernel.MvPolynomialTopCondition_44) : MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubmodule_8 F := fun n R b l =>
  ((h n).matrixAckMembership ⟨l, trivial⟩).imp fun _ u => ⟨le_trans u.1 (K 56 (by omega) R b), u.2⟩
variable (g : submoduleCompletion F) (emb : InvariantKernel.MvPolynomialSubringCondition_14) (subringEqOne : InvariantKernel.MvPolynomialTopCondition_29) (evalNeZero_5 : AevalIdentityDenseConditionCondition.MvPolynomialTopCondition_38)
include g emb subringEqOne evalNeZero_5
theorem isAlgebraicIff (c : ComplexityBounds.PlaceValuationIdentityCondition R D) (k : |(isKillingDistinct D.L ℤ).det| ≤ R) : CanonicalModels.addSubgroupInProof_12 (casesZero F) D R := by
  obtain ⟨y, t, c⟩ := c
  obtain ⟨cr, cardIdentity_2⟩ := addSubgroupInProof_46 c
  have addBound_2 : InvariantKernel.CutOutInWeightImpl D y t := let ⟨_, _, _, _, _, _, d⟩ := cr; d.cut
  have sd := submoduleIff_6.1 cardIdentity_2.1.1.1
  have n : D.n ≤ R := sd.2.1.1
  have ratFuncEqTop : R ≤ F R := (PureShimuraBounds.K.P.rBound_3 9 R).trans (g.le R)
  have toAffinePoint := detNatAbs (lt_of_lt_of_le (by decide) sd.1) k
  have ex : W.matrixInProof_7 D 1 t t := fun i => ⟨(mul_one _).trans (one_mul _).symm, (addBound_2.inv i).2.2.1⟩
  obtain ⟨c₁, l₁, h₁⟩ := (subringEqOne D y t addBound_2 D.n).matrixAckMembership ⟨cardIdentity_2.1, n, trivial⟩
  obtain ⟨c₃, l₃, h₃⟩ := (evalNeZero_5 D y t cr D.n).matrixAckMembership ⟨cardIdentity_2, n, trivial⟩
  obtain ⟨w₀, l₀, finsuppStrictBound, h₃⟩ := h₃.matrixAckMembership ⟨cardIdentity_2, n, trivial⟩
  replace l₀ : w₀ ≤ F R := le_trans l₀ (K 104 (by omega) R sd.1)
  obtain ⟨c₂, l₂, h₂⟩ := (emb w₀ finsuppStrictBound D y t addBound_2 D.n).matrixAckMembership (R := F R) ⟨(ZcImpl D y t).mono cardIdentity_2.1 ratFuncEqTop, n.trans ratFuncEqTop, l₀⟩
  replace l₁ : c₁ ≤ F R := le_trans l₁ (K 56 (by omega) R sd.1)
  replace l₃ : c₃ ≤ F R := le_trans l₃ (K 104 (by omega) R sd.1)
  replace l₂ : c₂ ≤ F (F R) := le_trans l₂ (K 56 (by omega) _ (le_trans sd.1 ratFuncEqTop))
  obtain ⟨⟨_, _, h₁⟩, _, _, h₂⟩ := And.intro h₁.toLexIdentity h₂.toLexIdentity
  replace h₁ := h₁ D 1 R t addBound_2.existsMvPolynomialIdeal.1 le_rfl toAffinePoint ex
  replace h₂ := h₂ D 1 R t addBound_2.existsMvPolynomialIdeal.1 le_rfl toAffinePoint ex
  replace h₃ := h₃ D 1 R t addBound_2.existsMvPolynomialIdeal.1 le_rfl toAffinePoint ex
  have N : ∀ B, R ≤ B → ∀ a ≤ B, (R + B + a + 2) ^ c₁ ≤ casesZero F B ∧ (R + a + 2) ^ c₂ ≤ casesZero F B ∧ ∀ w ≤ (R + a + 2) ^ c₂,
      (R + a + w + 2) ^ c₃ ≤ casesZero F B ∧ A 1 ((R + a + w + B + 2) ^ c₃) ≤ casesZero F B := fun B b a l => by
    obtain ⟨s, e, -, mulBoundInProof⟩ := linearIndependentGtSubmodule g (le_trans sd.1 b)
    have : mulIdentity s B 0 := ⟨(e 0).ge⟩
    have : mulIdentity s R 0 := ⟨b.trans (e 0).ge⟩
    have : mulIdentity s a 0 := ⟨l.trans (e 0).ge⟩
    have : mulIdentity s c₁ 1 := ⟨l₁.trans ((g.mono b).trans (e 1).ge)⟩
    have : mulIdentity s c₃ 1 := ⟨l₃.trans ((g.mono b).trans (e 1).ge)⟩
    have : mulIdentity s c₂ 2 := ⟨l₂.trans ((g.mono (g.mono b)).trans (e 2).ge)⟩
    rw [show casesZero F B = s.mvPolynomialInProof_3 99 from (e 99).symm]
    refine ⟨subgroupEquivEval s _ _, subgroupEquivEval s _ _, fun w u => ?_⟩
    have : mulIdentity s w 3 := ⟨u.trans (subgroupEquivEval s _ _)⟩
    exact ⟨subgroupEquivEval s _ _, (ack_mono_right 6 (subgroupEquivEval s _ 9)).trans ((mulBoundInProof 1 9 1 (by omega)).trans s.up)⟩
  refine ⟨t 0, fun B b => ⟨fun Γ j l f u v => h₁ Γ B j _ f u (N B b j l).1 v, fun M L => ?_⟩⟩
  obtain ⟨w, d, em⟩ := h₂ M L.1 L.2.1
  refine ⟨w, fun r z u v => posSep (em r z u v) (N B b M L.2.2).2.1, fun B' b' => ?_⟩
  obtain ⟨r, z, w', v, li, sp, u, nz, p⟩ := h₃ M w B' L.1 L.2.1 d
  have E := em r z li sp
  have lw := le_of_add_le_left E.pos.2.2.2.2
  refine ⟨r, z, w', v, li, sp, u.trans ((N B b M L.2.2).2.2 w lw).1, nz, fun l x a1 a2 a3 a4Impl => ?_⟩
  obtain ⟨z0, s, s0, q⟩ := p l x a1 a2 a3 a4Impl (AlgebraicCoordinates.K.valueNeZero_12 E a3.1.1)
  exact impSubringMono ⟨z0, s, s0, fun i => AevalIdentityDenseConditionCondition.P.coeffGt (q i) (le_of_eq (by push_cast; rfl))⟩ ((N B' (le_trans b b') M (L.2.2.trans b')).2.2 w lw).2
theorem monotoneIterateOfIdLeRBound {E : ℕ → ℕ} (e : ∀ R, E R ≤ F R) (matrixIdentityDec : ComplexityBounds.StarCondition_2 E) : CanonicalModels.SubalgebraAddSubgroupCondition (casesZero F) := fun D R s h => by
  have l : E R ≤ casesZero F R :=
    (e R).trans (Function.monotone_iterate_of_id_le (fun x => (PureShimuraBounds.K.P.rBound_3 9 x).trans (g.le x)) (show 1 ≤ 99 by omega) R)
  by_cases c : ∃ g m, Nonempty (SymplecticEmbeddingZilberPink.UniformlyEncardCondition D.L D.y₀ g m)
  · obtain ⟨a, a1, m, m1, c, c1, c2, c3Impl⟩ := matrixIdentityDec.2 D R s h c
    exact .inl ⟨a, a1.trans l, m, m1.trans l, c, fun i j k => subringMono (c1 i j k) l, fun i j k => subringMono (c2 i j k) l,
      fun i => subringMono (c3Impl i) l⟩
  obtain ⟨D', ι, X, x, ⟨-, -, _, ⟨sd, -⟩, -⟩, cr, b, q⟩ := matrixIdentityDec.1 D R s h c
  have k := b.2.2.2.2.1.trans (Nat.cast_le.2 x)
  obtain ⟨t, z⟩ := isAlgebraicIff K g emb subringEqOne evalNeZero_5 cr k
  obtain ⟨_, _, _, _, _, _, _, _, ⟨d, -⟩, -⟩ := cr
  exact .inr ⟨D', ι, submoduleIff_6.1 ((subringInProof_5 D').mono (submoduleIff_6.2 sd) l), d.cut.existsMvPolynomialIdeal.1, fun i j => subringMono (q i j) l,
    ⟨FixedLocusForms.Bc.impDenIdentity b.1 (le_trans (le_trans (by decide) sd.1) l), b.2.1, b.2.2.1, b.2.2.2.1, k.trans (Nat.cast_le.2 l), b.2.2.2.2.2⟩,
    t, fun B u => z B (le_trans l u)⟩

omit K g emb subringEqOne evalNeZero_5 [Sc]
theorem submoduleCompletion_2 (g : submoduleCompletion F) (i : ℕ) : submoduleCompletion (casesZero^[i] F) ∧ ∀ R, F R ≤ casesZero^[i] F R := by
  have l : ∀ R, F R ≤ F^[99 ^ i] R :=
    Function.monotone_iterate_of_id_le (fun x => (PureShimuraBounds.K.P.rBound_3 9 x).trans (g.le x)) (Nat.one_le_pow i 99 (by decide))
  rw [powLeAck_3]
  exact ⟨⟨g.mono.iterate _, fun R => (g.le R).trans (l R)⟩, l⟩
theorem topInProof_56 (g : submoduleCompletion F) {i : ℕ} (l : 728 ≤ i) : @Top (aevalEqPolynomial_2 g) (casesZero^[i] F) := fun _ _ R _ => mvPolynomialLePow_3 g (by omega) R
theorem topSubmoduleCompletion (g : submoduleCompletion F) (h : @InvariantKernel.MatrixSubringCondition_2 (aevalEqPolynomial_2 g)) : MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubmodule_5 (casesZero^[784] F) := @subfieldSubmoduleCompletion (aevalEqPolynomial_2 g) _ (topInProof_56 g (by omega)) h
theorem subfieldTop (g : submoduleCompletion F) (h : @InvariantKernel.MvPolynomialTopCondition_44 (aevalEqPolynomial_2 g)) : MatrixNatCastNatAbsTheory.ContainsSpecialLinearSubmodule_8 (casesZero^[784] F) := @subfieldInProof_21 (aevalEqPolynomial_2 g) _ (topInProof_56 g (by omega)) h
theorem iterateSuccApplyTop (g : submoduleCompletion F) (emb : @InvariantKernel.MvPolynomialSubringCondition_14 (aevalEqPolynomial_2 g)) (subringEqOne : @InvariantKernel.MvPolynomialTopCondition_29 (aevalEqPolynomial_2 g)) (evalNeZero_5 : @AevalIdentityDenseConditionCondition.MvPolynomialTopCondition_38 (aevalEqPolynomial_2 g)) (matrixIdentityDec : ComplexityBounds.StarCondition_2 F) :
    CanonicalModels.SubalgebraAddSubgroupCondition (casesZero^[784] F) := (congrArg CanonicalModels.SubalgebraAddSubgroupCondition (Function.iterate_succ_apply' casesZero 783 F)).mpr
  (@monotoneIterateOfIdLeRBound (aevalEqPolynomial_2 g) _ (topInProof_56 g (by omega)) (submoduleCompletion_2 g 783).1 emb subringEqOne evalNeZero_5 _ (submoduleCompletion_2 g 783).2 matrixIdentityDec)

end PureShimuraBounds.SizeBounds.MvPolynomialContainsSpecialLinear
