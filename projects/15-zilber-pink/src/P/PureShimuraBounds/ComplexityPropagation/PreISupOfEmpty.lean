import P.PureShimuraBounds.ComplexityPropagation.OfNatLeMono
import P.PureShimuraBounds.ComplexityPropagation.AlgebraicNumbersIffAdjoin

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.TotalDegreeOneMemRangeSuccIffTheory
open PureShimura Matrix PureShimuraBounds.AckLeAckLtAckRightTheory Submodule IntermediateField
open PureShimura.Top (dualNumber submoduleInProof_22)
open PureShimura.matrixInProof_3.TopAdjoinIUnionTheory (aevalIff_2 T comapIdentityIff aevalIffIdentity_16 cenIdentity_2 existsCoeffIffRefl eLeK algebraicNumbersIffAdjoin intermediateFieldAdjoin_34 factorialBound)
variable {F G : Sc} {R : ℕ} {D : Dt} {E : dualNumber} {p : submoduleInProof_22 D E}

theorem aevalIff_58 (g : submoduleCompletion F) (al : p.ForAllDataInProof) (s : mvPowerSeries_3 D R) : SubringCoeffCondition (F (F R)) (aevalIff_2 (T p)) := fun x m => by
  obtain ⟨sl, mvPolynomialInProof_9⟩ := submoduleIff_6.1 s
  have z := (K.ForAllDataInProof.intermediateFieldSubalgebraGt_2 (Fin D.n) (F R) (Set.range fun q : valuationSubringArithmeticAction × Fin D.n => ad D.L ℂ (LT.A.S q.1 (comapIdentity D.y₀)) q.2) (factorialBoundIdentity g s.1)
    ((Fintype.card_fin _).trans_le (sl.2.1.trans (le1Impl g R))) (by
      rintro _ ⟨q, rfl⟩ k
      exact subringInProof_73 g sl (fun i => algebraMapIff_2 q.1.toRingHom (algebraMapIff_2 Complex.ofRealHom (mvPolynomialInProof_9 i))) q.2 k.1)).1
  have U : ∀ y : MatrixMvPolynomialCondition D.n ℚ, y ∈ aevalIff_2 (T p) ↔ ∀ l ∈ Set.range fun q : valuationSubringArithmeticAction × Fin D.n => ad D.L ℂ (LT.A.S q.1 (comapIdentity D.y₀)) q.2,
      l ⬝ᵥ (fun i => (y i : ℂ)) = 0 := fun y => (comapIdentityIff al).trans ⟨fun h => Set.forall_mem_range.2 fun q => congrFun (h q.1) q.2,
    fun h σ => funext fun k => h _ ⟨(σ, k), rfl⟩⟩
  have d0 : ((∏ i, (x i).den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (x i).den_nz)
  rw [← inv_smul_smul₀ d0 x]
  refine Submodule.smul_mem _ _ ((AddSubgroup.closure_le (span ℚ {x ∈ aevalIff_2 (T p) | submoduleInProof_32 (F (F R)) x}).toAddSubgroup).2
    (fun y a => subset_span (s := {x ∈ aevalIff_2 (T p) | submoduleInProof_32 (F (F R)) x}) ⟨(U y).2 a.1, fun i => ?_⟩)
    (z _ ((U _).1 (Submodule.smul_mem _ _ m)) fun i => ?_))
  · have := (a.2 i).2
    rw [← Rat.coe_int_num_of_den_eq_one (a.2 i).1] at this ⊢
    exact subringInProof_14 (le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (monotoneSubmoduleCompletion g (F R) (k := 1)))) (b2Impl (factorialBoundIdentity g (factorialBoundIdentity g s.1)))
  · obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    rw [Pi.smul_apply, smul_eq_mul, e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul]
    exact Rat.den_intCast _
theorem pre (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (g : submoduleCompletion F) (submoduleEqM : GenNeBotCondition F) (residueEqZero : PrimrecSubringCondition F) (s : mvPowerSeries_3 D R) (al : p.ForAllDataInProof) (n0 : 0 < D.n) :
    SubmoduleTopCondition_4 (F^[5] R) D E submoduleInProof_22.ForAllDataInProof := by
  obtain ⟨𝔱, b⟩ := factorialBound a2 D ⟨E, p, al⟩
  obtain rfl := aevalIffIdentity_16 a2 al b
  have sl := (submoduleIff_6.1 s).1
  have t := aevalIff_58 g al s
  obtain ⟨j⟩ : Nonempty (Fin p.m) := by_contra fun z => by
    have := not_nonempty_iff.1 z
    have e := p.sum.1
    rw [iSup_of_empty] at e
    exact one_ne_zero (congrFun ((Submodule.mem_bot ℚ).1 (e.ge (Submodule.mem_top (x := 1)))) ⟨0, n0⟩)
  have sf : SubringMonoCondition (F^[4] R) E := eLeK a2 (adjoin_le_iff.2 fun _ a => a.1) j ⟨0, (p.P j).aevalIff_3.2⟩ t (fun a m => m.1) fun a m l lE e =>
    subset_adjoin _ _ ⟨lE, (submoduleEqM _ _ (containsSpecialLinear_2 g s.1 3) ((Fintype.card_fin _).trans_le (sl.2.1.trans (up g R 0 3)))).2 _ l _
      (subringInProof_73 g (sl.mono (up g R 0 2)) fun i => algebraMapIff_2 (Rat.castHom ℂ) (m.2 i)) ((p.P j).mem _).1 e⟩
  choose P' hP using fun j => residueEqZero D _ D.y₀ E _ _ _ (p.P j) _ E (sl.mono (up g R 0 4)) b.1 (cenIdentity_2 b) (t.mono (up g R 2 4)) sf
    fun a m i => existsCoeffIffRefl a2 m j i
  refine ⟨submoduleMono (up g R 0 5) s, sf.mono (up g R 4 5), { p with
    P := P'
    mulEqPow_2 := fun j => ⟨algebraicNumbersIffAdjoin (p.mulEqPow_2 j).1 (hP j).2.2, (p.mulEqPow_2 j).2.1, (p.mulEqPow_2 j).2.2.1, (hP j).2.1 ▸ (p.mulEqPow_2 j).2.2.2⟩ },
    fun j => ?_, fun j => (hP j).1⟩
  show ∀ σ μ, PureShimura.Lie.TwoNegCondition (p.A j) ((P' j).μ σ) μ → ∃ σ', (P' j).μ σ' = μ
  rw [(hP j).2.1]
  exact al j
theorem selImpl (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (h : WithTopCondition F G) (submoduleEqM : GenNeBotCondition F) (residueEqZero : PrimrecSubringCondition F) : ValuationSubringTranscendental G := fun D R s sl => by
  have g := h.1
  have k2Impl : ∀ 𝔱, matrixInProof_3.ContainsSpecialLinearImpl D D.y₀ 𝔱 → MatrixContainsSpecialLinearCondition_2 (G R) D D.y₀ 𝔱 := let ⟨_, _, al⟩ := sl; fun 𝔱 b =>
    ⟨submoduleMono (h.valuationBound_10 R 0) s, b, (aevalIffIdentity_16 a2 al b).symm ▸ (aevalIff_58 g al s).mono (h.valuationBound_10 R 2), (submoduleIff_6.1 s).2.mono (h.valuationBound_10 R 0)⟩
  have k4 := fun E (p : submoduleInProof_22 D E) al n0 => (pre (p := p) a2 g submoduleEqM residueEqZero s al n0).mono (h.valuationBound_10 R 5)
  refine ⟨(factorialBound a2 D sl).imp k2Impl, k2Impl, D.n.eq_zero_or_pos.elim (fun n0 => ?_) fun n0 => sl.imp fun E ⟨p, al⟩ => k4 E p al n0, k4⟩
  have i : IsAlgebraicSubringCondition (G R) Complex.I := K.P.polynomialMonomial (s.1.trans (h.valuationBound_10 R 0)) 1 (by omega) (by simp)
  exact ⟨adjoin ℚ {Complex.I}, submoduleMono (h.valuationBound_10 R 0) s, adjoin.mono ℚ _ _ (Set.singleton_subset_iff.2 ⟨mem_adjoin_simple_self ℚ _, i⟩),
    ⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      intermediateFieldAdjoin_34 (IsIntegral.of_pow two_pos (Complex.I_sq ▸ isIntegral_one.neg)),
      ⟨top_le_iff.1 fun x _ => (show x = 0 from funext fun i => (i.cast n0).elim0) ▸ Submodule.zero_mem _, fun j => j.elim0⟩,
      fun j => j.elim0⟩, fun j => j.elim0, fun j => j.elim0⟩

end PureShimuraBounds.ComplexityBounds.TotalDegreeOneMemRangeSuccIffTheory
