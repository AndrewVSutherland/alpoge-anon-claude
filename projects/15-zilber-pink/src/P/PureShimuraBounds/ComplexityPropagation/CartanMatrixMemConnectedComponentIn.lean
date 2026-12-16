import P.PureShimuraBounds.ComplexityPropagation.OfNatLeMono
import P.PureShimuraVarieties.AdelicGaloisAction.PderivGtMatrix

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimuraBounds.ComplexityBounds
open PureShimura Matrix Module Complex PureShimura.L PureShimura.Top.U
open PureShimura.Lie (IntermediateFieldMatrixSubmoduleData FiniteDimensionalStarCondition RankMatrixCondition matrixInProof_65 TwoNegCondition PtsBijOnCondition MatrixCondition_9 colIdentity)
open PureShimura.Top (dualNumber KInProof submoduleInProof_22 SubfieldWittVectorCondition)
variable {F G : Sc} {R r : ℕ} {D : Dt} {E E' : dualNumber} {A : ElimZeroCondition r}

theorem existsIccRange (mv : Lie.IsAlgClosedCharZeroCondition_3) {n} {L : LieLattice n} {J} (P : IntermediateFieldMatrixSubmoduleData L J E A ⊤) (j : J ∈ pts L) (valuationBound_23 : FiniteDimensionalStarCondition E') (cm : FiniteDimensionalStarCondition E) (le : E' ≤ E)
    (hk : 3 ^ r * finrank ℚ E' ≤ finrank ℚ E) (F : P.FullImpl) (h : ∀ σ σ' : valuationSubringArithmeticAction, (∀ a ∈ E', σ a = σ' a) → P.μ σ = P.μ σ') :
    ∃ (J' : _) (P' : IntermediateFieldMatrixSubmoduleData L J' E A ⊤), ∀ σ, TwoNegCondition A (P.μ σ) (P'.μ σ) ∧ ∀ ν, TwoNegCondition A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨f, hf⟩ : ∃ f : Fin (3 ^ r) → Fin r → ℤ, Set.Icc (-1) 1 ⊆ Set.range f :=
    ⟨fun i j => (finFunctionFinEquiv.symm i j).1 - 1, fun ν a => ⟨finFunctionFinEquiv fun j => ⟨(ν j + 1).toNat, by
      have : ν j ≤ 1 := a.2 j
      omega⟩, funext fun j => by
        have : -1 ≤ ν j := a.1 j
        simp only [Equiv.symm_apply_apply]; omega⟩⟩
  have := cm.1
  obtain ⟨t, t1, t2⟩ := overSpec (fun L c => (SiegelModularVarieties.F.cardinalInProof L c).1) le hk f
  obtain ⟨a, ha, a1⟩ := valuationBound_23.2.1
  have a0 : ∀ σ : ℂ ≃+* ℂ, (σ a).im ≠ 0 := fun σ e => a1 (conj_eq_iff_im.1
    (σ.injective ((valuationBound_23.2.2 σ a ha).2.trans (conj_eq_iff_im.2 e))))
  obtain ⟨J', b, P', F', e⟩ := existsFull mv P j cm F (le ha) a0 t t1
  have p : ∀ (σ : ℂ ≃+* ℂ) ν, 0 < (σ a).im → TwoNegCondition A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := fun σ ν s w => by
    obtain ⟨J₁, b₁, P₁, -, e₁⟩ := existsFull mv P j cm F (le ha) a0 (fun _ => ν) fun _ _ _ => rfl
    obtain ⟨i, rfl⟩ := hf ((e₁ σ).2 s w ▸ box P₁ (connectedComponentIn_subset _ _ b₁) σ)
    obtain ⟨σ', x, y⟩ := t2 σ i
    exact ⟨σ', ((e σ').2 (by rwa [x a ha]) (by rwa [h σ' σ x, y])).trans y⟩
  refine ⟨J', P', fun σ => ⟨(e σ).1, fun ν w => ?_⟩⟩
  rcases lt_or_gt_of_ne (a0 σ) with s | s
  · obtain ⟨σ', x⟩ := p (σ.trans starRingAut) (-ν) (neg_pos.2 s) (by
      rw [PullBindCondition.conj P σ _ fun _ _ => rfl]; exact negMemMemOfEqOfMemGt w)
    exact ⟨σ'.trans starRingAut, by rw [PullBindCondition.conj P' σ' _ fun _ _ => rfl, x, neg_neg]⟩
  · exact p σ ν s w
theorem liePosOfNeZero (s : mvPowerSeries_3 D R) {J} (x : J ∈ pts D.L) (v : submoduleInProof_32 R J) : mvPowerSeries_3 ⟨_, D.L, J, x⟩ R := submoduleIff_6.2 ⟨(submoduleIff_6.1 s).1, v⟩
theorem lieInProof_87 (s : W.IsStarProjectionCondition D) : Lie.SubmoduleColIdentityCondition D.L := ⟨Nat.pos_of_ne_zero fun e => s.1 (funext fun i => (Fin.cast e i).elim0), s.2⟩
theorem sym (matrixEqAeval : MatrixCondition_9) {n} {L : LieLattice n} {J} (P : IntermediateFieldMatrixSubmoduleData L J E A ⊤) (y : ∀ σ, Lie.TwoNegCondition_2 A (P.μ σ)) {σ} (z : P.μ σ ≠ 0)
    (sumLeMul : ¬ Lie.Ab A (Set.range P.μ)) : Aᵀ = A ∧ 2 ≤ r := by
  rcases (matrixEqAeval r A (Set.range P.μ) P.aevalIff_3.1 (Set.forall_mem_range.2 y) ⟨_, ⟨σ, rfl⟩, z⟩).resolve_left sumLeMul with h | h | h
  · exact (isSymmSubmatrixEq h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega
  · exact (isSymmSubmatrixEq h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega
  · exact ⟨(isSymmSubmatrixEq h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩
section
variable (g : submoduleCompletion F)
include g
theorem existsMatrixCast (hc : PtsBijOnCondition) (m0 : Lie.IsAlgClosedCharZeroCondition_3) (ext : PtsMatrixCondition F) (mv : IsAlgClosedCharZeroCondition_3 F) (P : IntermediateFieldMatrixSubmoduleData D.L D.y₀ E' A ⊤) (s : mvPowerSeries_3 D R) (p : submoduleAddSubmonoid R P) (f : SubringMonoCondition R E)
    (valuationBound_23 : FiniteDimensionalStarCondition E') (cm : FiniteDimensionalStarCondition E) (le : E' ≤ E) (h : 3 ^ r * finrank ℚ E' ≤ finrank ℚ E) :
    ∃ (D' : Dt) (φ : Matrix (Fin D'.n) (Fin D.n) ℤ), RankMatrixCondition D'.L D.L φ ∧ KInProof D D' (φ.map (Int.cast : ℤ → ℚ)) 0 ∧
      SubfieldWittVectorCondition D' (LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) ∧ mvPowerSeries_3 D' (F (F R)) ∧ subalgebraInProof_3 (F (F R)) (φ.map (Int.cast : ℤ → ℚ)) ∧
      ∃ P' : IntermediateFieldMatrixSubmoduleData D'.L D'.y₀ E A ⊤, P'.FullImpl ∧ submoduleAddSubmonoid (F (F R)) P' ∧ ∀ σ, TwoNegCondition A (P.μ σ) (P'.μ σ) ∧ ∀ ν, TwoNegCondition A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨D₁, φ, s1, s2, a, b, c, Q, u, e, q⟩ := ext D E' r A P R s valuationBound_23 p E cm le f
  obtain ⟨J₀, P₀, y⟩ := existsIccRange m0 Q D₁.mem valuationBound_23 cm le h u fun σ σ' h => e ▸ neg_inj.1
    ((PullBindCondition.conj P σ (σ.trans starRingAut) fun _ _ => rfl).symm.trans (PullBindCondition.conj P σ' _ fun a b => congrArg star (h a b)))
  obtain ⟨J', x, P', v1, v2, v3, gLePow⟩ := mv D₁ E r A Q _ s1 cm q u P₀.μ (fun σ => (y σ).1) (PullBindCondition.conj P₀)
  rw [e, ← v2] at y
  rw [toREqCardIdentity] at b
  refine ⟨⟨_, D₁.L, J', connectedComponentIn_subset _ _ x⟩, φ, a, matrixZeroMul hc (castInProof_21 a) (injectiveCast a.1)
    (mem_connectedComponentIn D.mem) (b ▸ D₁.mem) (b ▸ x), ⟨subLinearMap (castInProof_21 a), c.trans (Submodule.span_mono ?_)⟩,
    liePosOfNeZero (submoduleMono (le1Impl g _) s1) _ gLePow, (s2.map (Int.castRingHom ℚ)).mono (le1Impl g _), P', v1, v3, y⟩
  rintro _ ⟨ω, s, v, rfl⟩
  exact ⟨ω, s, _, ⟨v, rfl⟩, rfl⟩
theorem subalgebraIdentity_26 (prodIdentity_2 : ContainsSpecialLinearTopCondition_2 F) {m : ℕ} {B H : Fin m → Dt} {ρ : ∀ j, Matrix (Fin (B j).n) (Fin D.n) ℚ} {α : ∀ j, Matrix (Fin (H j).n) (Fin (B j).n) ℚ}
    (b : ContainsSpecialLinearImpl R) (l : m ≤ R) (h : ∀ j, D.Hom (B j) (ρ j)) (k : ∀ x, (∀ j, ρ j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ isAdicCompleteIdeal x = 0)
    (a : ∀ j, KInProof (B j) (H j) (α j) 0) (s : ∀ j, mvPowerSeries_3 (H j) R ∧ (B j).n ≤ R ∧ subalgebraInProof_3 R (α j) ∧ subalgebraInProof_3 R (ρ j)) : ∃ D' ι π γ, DsImpl D' H ι π ∧
      mvPowerSeries_3 D' (F^[3] R) ∧ (∀ j, subalgebraInProof_3 (F^[3] R) (π j) ∧ π j * γ = α j * ρ j) ∧ KInProof D D' γ 0 ∧ subalgebraInProof_3 (F^[3] R) γ := by
  obtain ⟨D', ι, π, d, s1, s2⟩ := prodIdentity_2 R m H b l fun j => (s j).1
  obtain ⟨γ, e, u⟩ := d.linearIndependentIdentity h k a
  simp only [mulVec_zero, Finset.sum_const_zero] at u
  refine ⟨D', ι, π, γ, d, submoduleMono (up g R 1 3) s1, fun j => ⟨subringInProof_5.mono (up g R 1 3) (s2 j).2, e j⟩, u, ?_⟩
  rw [← Matrix.one_mul γ, ← d.sum, Matrix.sum_mul]
  refine subringMembership_15 g (containsSpecialLinear_2 g b 2) (((Finset.card_fin m).trans_le l).trans (up g R 0 2)) fun j _ => ?_
  rw [Matrix.mul_assoc, e]
  exact mulMemNonunits g (factorialBoundIdentity g b) (((Fintype.card_fin _).trans_le (s j).1.2.1.1).trans (le1Impl g R)) (s2 j).1
    (mulMemNonunits g b ((Fintype.card_fin _).trans_le (s j).2.1) (s j).2.2.1 (s j).2.2.2)
end

theorem matrixIdentityDec (h : WithTopCondition F G) (hc : PtsBijOnCondition) (matrixEqAeval : MatrixCondition_9) (m0 : Lie.IsAlgClosedCharZeroCondition_3) (pj : MvPolynomialMulIdentityCondition F) (selImpl : ValuationSubringTranscendental F) (fullEqSingle : PtsCondition F) (mv : IsAlgClosedCharZeroCondition_3 F) (ext : PtsMatrixCondition F) (injectiveIdentity : LieRangeCondition_2 F)
    (dec : MatrixSubalgebraCondition_3 F) (prodIdentity_2 : ContainsSpecialLinearTopCondition_2 F) (factorialBound : NumberFieldFinrankCondition_2 F) : MatrixSubmoduleCondition_3 G := fun D R s => by
  classical
  have g := h.1
  have b := containsSpecialLinear_2 g s.1
  obtain ⟨m, matrixIdentity_5, H, π, ι₀, a, -, k⟩ := dec D R s
  replace matrixIdentity_5 := fun j => (matrixIdentity_5.trans s.2.1.1).trans (up g R 0 j)
  have one : ∀ j, ∃ (B : Dt) (α : _) (E : _) (r : ℕ) (A : ElimZeroCondition r) (Q : IntermediateFieldMatrixSubmoduleData B.L B.y₀ E A ⊤), KInProof (H j) B α 0 ∧ FiniteDimensionalStarCondition E ∧
      (Aᵀ = A ∧ 2 ≤ r ∧ ∃ σ, Q.μ σ ≠ 0) ∧ mvPowerSeries_3 B (F^[4] R) ∧ subalgebraInProof_3 (F^[4] R) α ∧ submoduleAddSubmonoid (F^[4] R) Q := fun j => by
    obtain ⟨J, x, E, r, A, cm, P, y, p, v⟩ := fullEqSingle _ _ (a j).1 (lieInProof_87 (a j).2.1)
    have x' := connectedComponentIn_subset _ _ x
    have J0Impl : J ≠ 0 := fun z => (a j).2.1.1 (yEqZero_6 (D := ⟨_, _, J, x'⟩) hc z
      ((connectedComponentIn_eq x).le (mem_connectedComponentIn (H j).mem)))
    obtain ⟨σ, z⟩ := valueNeZero_34 P x' J0Impl
    have e : matrixInProof_4 1 *ᵥ J = J := by simp [matrixInProof_4]
    have l : KInProof (H j) ⟨_, _, J, x'⟩ 1 0 := matrixZeroMul hc (fun x => by simp) (fun _ _ e => by simpa using e) x (e.symm ▸ x')
      (e.symm ▸ mem_connectedComponentIn x')
    have s1 := liePosOfNeZero (submoduleMono (up g R 1 2) (a j).1) x' v
    by_cases c : Lie.Ab A (Set.range P.μ)
    · obtain ⟨B, α, c1, c2, c3Impl, r', ofNatCond, P', -, ofNatCond_2, dvdRflAlg⟩ := injectiveIdentity ⟨_, _, J, x'⟩ E r A P _ s1 cm p J0Impl c
      exact ⟨B, α, E, r', _, P', by simpa using matrixInProof_412 l c1, cm, ⟨CartanMatrix.A_isSymm r', ofNatCond, ofNatCond_2⟩, submoduleMono (up g R 3 4) c3Impl, subringInProof_5.mono (up g R 3 4) c2,
        dvdRflAlg.mono (up g R 3 4)⟩
    · exact ⟨⟨_, _, J, x'⟩, 1, E, r, A, P, l, cm, ⟨(sym matrixEqAeval P y z c).1, (sym matrixEqAeval P y z c).2, σ, z⟩, submoduleMono (up g R 2 4) s1, fun i k => by
        rw [one_apply]; split_ifs; exacts [filterIff_2 (b 4), AckLeAckLtAckRightTheory.subringCard (b2Impl (b 4))], p.mono (up g R 2 4)⟩
  choose B α E' r A Q l valuationBound_23 t s1 s2 s3Impl using one
  obtain ⟨G₀, ι, ρ, γ, d, d1, d2, d3, mulLePow⟩ := subalgebraIdentity_26 g prodIdentity_2 (b 4) (matrixIdentity_5 4) (fun j => (a j).2.2.2.2.1) k l fun j =>
    ⟨s1 j, (a j).1.2.1.1.trans (up g R 1 4), s2 j, subringInProof_5.mono (up g R 1 4) (a j).2.2.1⟩
  obtain ⟨p, pl, E, r1, r2, cm, f, sp, e⟩ := factorialBound (F^[7] R) (Finset.univ.image E') _ (b 7) le_rfl fun E h => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact ⟨valuationBound_23 j, (s3Impl j).1.mono (up g R 4 7)⟩
  choose H' φ _ q1Impl q2Impl q3Impl q4Impl P' q5 _ q6 using fun j =>
    have t := e _ (Finset.mem_image_of_mem E' (Finset.mem_univ j))
    existsMatrixCast g hc m0 ext mv (Q j) (submoduleMono (up g R 4 8) (s1 j)) ((s3Impl j).mono (up g R 4 8)) f (valuationBound_23 j) cm t.1 (le_trans (Nat.mul_le_mul_right _
      ((powBoundInProof_527 g (b 4) ((pj _ _ _ _ _ _ _ _ (submoduleIff_6.1 (s1 j)).1 (mem_connectedComponentIn (B j).mem) (valuationBound_23 j) (s3Impl j)).1.trans (s1 j).2.1.1)).trans
        (up g R 5 7))) t.2)
  obtain ⟨D', ι', ρ', β, c, c1, c2, c3Impl, ofNatCond⟩ := subalgebraIdentity_26 g prodIdentity_2 (b 10) (matrixIdentity_5 10) (fun j => (d.smImpl j).hom (d.y0Impl j)) (fun x h y _ => by
    rw [xEqY_27 d.sum (x := x) (y := 0) fun j => (h j).trans (mulVec_zero _).symm,
      show isAdicCompleteIdeal (0 : MatrixMvPolynomialCondition G₀.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]) q1Impl fun j =>
    ⟨q3Impl j, (s1 j).2.1.1.trans (up g R 4 10), q4Impl j, subringInProof_5.mono (up g R 7 10) (d2 j).1⟩
  obtain ⟨q, w⟩ := c.pre cm fun j => by
    obtain ⟨t1, t2, σ, t3Impl⟩ := t j
    obtain ⟨σ', univPiFinset⟩ := (q6 j σ).2 _ mulVecNegAbel
    exact ⟨submoduleInProof_286 (P' j) cm ⟨q5 j, t1, t2, σ', by rwa [univPiFinset]⟩, fun _ σ ν w => (q6 j σ).2 ν (mulVecAddAbel (q6 j σ).1 w)⟩
  refine ⟨D', _, 0, _, by simpa using matrixInProof_412 d3 c3Impl, SubmoduleForAllDataCondition.mono (h.valuationBound_10 R 14) ⟨(linearMapRange_3 ofNatCond).mono (up g R 13 14), c.natDegreeIdentity (subLinearMap c3Impl.lie) q2Impl ?_, E,
    D'.n.eq_zero_or_pos.elim (fun z => ⟨submoduleMono (up g R 13 14) c1, f.mono (up g R 8 14), q, w, fun j => (((q.P j).mem ⟨0, (q.P j).aevalIff_3.2⟩).1
      (funext fun i => (Fin.cast z i).elim0)).elim⟩) ((selImpl D' _ c1 ⟨E, q, w⟩).2.2.2 E q w), p, pl.trans (up g R 8 14), r1, r2,
      fun ν n1 n2Impl f f1 f2 => sp ν n1 n2Impl f f1 (f2.trans ((β.mulVecLin.finrank_range_le.trans_eq (finrank_fin_fun ℚ)).trans d1.2.1.1))⟩,
    subringInProof_5.mono (h.valuationBound_10 R 14) (mulMemNonunits g (b 13) (((Fintype.card_fin _).trans_le d1.2.1.1).trans (up g R 7 13)) ofNatCond (subringInProof_5.mono (up g R 7 13) mulLePow)),
    fun _ => AckLeAckLtAckRightTheory.subringCard ((b2Impl s.1).trans (h.valuationBound_10 R 0)), fun y _ => ?_⟩
  · rintro j _ ⟨x, rfl⟩
    exact ⟨_, ⟨ι j *ᵥ x, rfl⟩, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, (c2 j).2, ← mulVec_mulVec, (d.smImpl j).productSubmodules]⟩
  · rw [add_zero, mulIdentity_4, ← mulVec_mulVec, LinearMap.range_eq_map, submoduleIdentity_3]
    exact ⟨_, yMemSubmodule, rfl⟩

theorem valuationBoundLie (h : WithTopCondition F G) (l1 : SiegelModularVarieties.coefficientNormImpl) (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) (hc : PtsBijOnCondition) (c0 : Lie.SubringCharZeroCondition) (matrixEqAeval : MatrixCondition_9) (m0 : Lie.IsAlgClosedCharZeroCondition_3) (pj : MvPolynomialMulIdentityCondition F) (fullEqSingle : PtsCondition F)
    (evalEqFderiv : SubringCharZeroCondition F) (mv : IsAlgClosedCharZeroCondition_3 F) (ext : PtsMatrixCondition F) (factorialBound : NumberFieldFinrankCondition_2 F) (natDegreeEqQ : PtsFullCondition F) : StarCondition_2 G := by
  have g := h.1
  refine ⟨fun D R d s notBallCountable => ?_, fun D R d s ⟨_, _, ⟨c⟩⟩ => ?_⟩ <;> obtain ⟨J, x, E', r, A, valuationBound_23, P, y, p, v⟩ := fullEqSingle D R d (lieInProof_87 s) <;>
    have x' := connectedComponentIn_subset _ _ x <;> have rangeMeasure : D.X = hermitianDomain D.L J := connectedComponentIn_eq x <;>
    have d1 := liePosOfNeZero (submoduleMono (le1Impl g R) d) x' v
  swap
  · obtain ⟨k, k1Impl, m, m1, c', c1, c2, c3Impl⟩ := evalEqFderiv ⟨_, _, J, x'⟩ E' r A P _ d1 valuationBound_23 p ((c0 _ _ _ x' _ _ _ P valuationBound_23).2 ⟨_, _, connectedComponentInNonemptyIffMem l1 on c x⟩)
    obtain ⟨τ, a, b⟩ := on k _ m _ J c' x' _ (rangeMeasure.le (mem_connectedComponentIn D.mem))
    have l := h.valuationBound_10 R 2
    exact ⟨k, k1Impl.trans l, m, m1.trans l, { c' with τ₀ := τ, mem := a.1, ofRealIdentity := (((l1 k).1 τ a.1).2.2.2.2 _).2 b.symm },
      fun i => subringInProof_5.mono l (c1 i), fun i => subringInProof_5.mono l (c2 i), c3Impl.mono l⟩
  have b := containsSpecialLinear_2 g d.1
  obtain ⟨J0Impl, sumLeMul⟩ := not_or.1 fun h => notBallCountable (let ⟨g, m, ⟨c⟩⟩ := (c0 _ _ _ x' _ _ _ P valuationBound_23).1 h
    ⟨g, m, connectedComponentInNonemptyIffMem l1 on c (rangeMeasure.le (mem_connectedComponentIn D.mem))⟩)
  obtain ⟨σ, z⟩ := valueNeZero_34 P x' J0Impl
  have t := sym matrixEqAeval P y z sumLeMul
  obtain ⟨q, ql, E, p1, p2, cm, submoduleZMod, sp, e⟩ := factorialBound (F R) {E'} _ (b 1) le_rfl (by simpa using ⟨valuationBound_23, p.1⟩)
  obtain ⟨le, e⟩ := e E' (Finset.mem_singleton_self _)
  have := valuationBound_23.1
  have pairIdentity : 0 < finrank ℚ E' := finrank_pos
  obtain ⟨D', φ, a, l, f, s1, s2, P', primeInProof, s3Impl, w⟩ := existsMatrixCast g hc m0 ext mv (D := ⟨_, _, J, x'⟩) P (submoduleMono (up g R 1 2) d1) (p.mono (up g R 1 2)) submoduleZMod valuationBound_23 cm le
    (le_trans (Nat.mul_le_mul_right _ (powBoundInProof_527 g d.1 ((pj D _ _ _ _ _ _ P (submoduleIff_6.1 d1).1 x valuationBound_23 p).1.trans d.2.1.1))) e)
  obtain ⟨σ', o⟩ := (w σ).2 _ mulVecNegAbel
  have i := injectiveCast a.1
  obtain ⟨y', t', m, ϱ, ψ, a', z', e', dt, -⟩ := natDegreeEqQ D' _ ⟨fun h => z (funext fun i => by
      have := P'.torsionPoints σ' i
      rw [show comapIdentity D'.y₀ = 0 from funext fun k => Complex.ofReal_eq_zero.2 (congrFun h k), colIdentity, valueEqZero, zero_mulVec, o] at this
      simpa using (smul_eq_zero.1 this.symm).resolve_right (PullBindCondition.evalIffFilter P' σ' i)), (posOfNeZeroMem P' D'.mem).2⟩
    (mulDistinct_8 P' D'.mem cm primeInProof (((b2Impl (b 1)).trans (Nat.le_mul_of_pos_right _ pairIdentity)).trans e))
    ⟨s1, _, mem_connectedComponentIn D'.mem, E, r, A, P', cm, primeInProof, t.1, t.2, s3Impl⟩
  refine ⟨D', _, (isKillingDistinct D'.L ℤ).det.natAbs, le_trans (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (rBound_9 (submoduleDet g (b 7)
      (((Fintype.card_fin _).trans_le s1.2.1.1).trans (up g R 4 7)) (subringInProof_94 g (submoduleIff_6.1 s1).1))))) (h.valuationBound_10 R 8),
    SubmoduleForAllDataCondition.mono (h.valuationBound_10 R 4) ⟨linearMapRange_3 s2, f, E, ⟨s1, s3Impl.1, submoduleInProof_286 P' cm ⟨primeInProof, t.1, t.2, σ', o ▸ z⟩, fun _ σ ν v => (w σ).2 ν (mulVecAddAbel (w σ).1 v),
      fun _ => s3Impl⟩, q, ql.trans (up g R 2 4), p1, p2, fun ν n1 n2Impl g g1 g2 => sp ν n1 n2Impl g g1 (g2.trans
        (((LinearMap.finrank_range_le _).trans_eq (finrank_fin_fun ℚ)).trans d1.2.1.1))⟩,
    ⟨y', t', m, ϱ, ψ, a', z', e', dt.mono (h.valuationBound_10 R 5)⟩, ⟨⟨1, one_pos, le_rfl, fun i j => by simp⟩,
      (LinearMap.finrank_range_of_inj i).trans (finrank_fin_fun ℚ), l.lie,
      fun y h => (congrArg (· ∈ D'.X) (add_zero _)).mp (l.mem y (rangeMeasure.le h)), by simp, f.2.trans (Submodule.span_mono ?_)⟩, subringInProof_5.mono (h.valuationBound_10 R 4) s2⟩
  rintro _ ⟨ω, c, _, ⟨v, rfl⟩, rfl⟩
  exact ⟨ω, v, c, rfl⟩
end PureShimuraBounds.ComplexityBounds
