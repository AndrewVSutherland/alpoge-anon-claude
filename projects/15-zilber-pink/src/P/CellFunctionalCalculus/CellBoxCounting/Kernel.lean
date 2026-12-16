module

public import P.AbcPolynomialMethod.ArtinHasseExponentials.DepRPos
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl
import P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

private theorem monoMapInfLeLe {L : Type*} [CompleteRankLattice L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (hZImpl : Z ≤ Y ⊔ V' ⊔ T) :
    val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have hIndepEqMono : V ⊓ (Y ⊔ V') ≤ Y :=
    (inf_le_inf_left V (sup_le (hY.le.trans (sup_le_sup_left inf_le_right _))
      le_sup_right)).trans (by
      rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, inf_comm V', hV.inf_eq_bot, sup_bot_eq]
      exact inf_le_left)
  have e₁ := RealValuedLattice.val_sup_add_val_inf (E ⊓ (Y ⊔ V' ⊔ T)) (Y ⊔ V')
  rw [inf_assoc, inf_eq_right.2 (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)] at e₁
  linarith [RealValuedLattice.val_sup_add_val_inf (Y ⊔ V') T, CompleteRankLattice.padicValRatNonneg ((Y ⊔ V') ⊓ T),
    RealValuedLattice.strictMonotoneLe (inf_le_inf_left E hZImpl),
    RealValuedLattice.strictMonotoneLe (le_inf inf_le_left ((inf_le_inf_right _ hE).trans hIndepEqMono) : E ⊓ (Y ⊔ V') ≤ E ⊓ Y),
    RealValuedLattice.strictMonotoneLe (sup_le inf_le_right le_sup_left : E ⊓ (Y ⊔ V' ⊔ T) ⊔ (Y ⊔ V') ≤ Y ⊔ V' ⊔ T)]
section measurabilityInProof
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

private theorem polynomialIdentity_46 {g : M.toSubmoduleSystem.subalgebraEnd} {f : Polynomial K} (hf : f.coeff 0 = 1)
    {n : ℕ} {A : M.Sub Unit} (hA : A ≤ Sub.subInProof_18 (g ^ n) ⊥) :
    rank (A.subInProof_3 (Polynomial.aeval g f) : M.Sub Unit) = rank A := by
  obtain ⟨Q, H, hp⟩ := ((Polynomial.irreducible_X (R := K)).coprime_iff_not_dvd.2
    (by rw [Polynomial.X_dvd_iff, hf]; exact one_ne_zero)).pow_left (m := n)
  have e := congrArg (Polynomial.aeval g) hp
  simp only [map_add, map_mul, map_one, Polynomial.aeval_X_pow] at e
  refine le_antisymm (FiniteMassSubmoduleSystem.valueNonneg_51 _ _)
    ((powLePowLeftSuccLeSuccLe ?_).trans (FiniteMassSubmoduleSystem.valueNonneg_51 (Polynomial.aeval g H) _))
  rw [← Sub.mulIdentity_15]
  nth_rw 1 [← Sub.aIdentity_4 A, ← e]
  refine (Sub.addBound_11 _ _ A).trans (sup_le ?_ le_rfl)
  rw [Sub.mulIdentity_15]
  exact ((Sub.monotoneLLe _ ((Sub.galoisConnectionSub _).l_le hA)).trans (Sub.subEqBot_5 _).le).trans bot_le
private theorem polynomialLeB {g : M.toSubmoduleSystem.subalgebraEnd} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.subInProof_18 (g ^ n) ⊥) (h : ∀ i ≤ n, A.subInProof_3 (g ^ i) ≤ B) :
    A.subInProof_3 (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.sumLeB fun i _ => (Sub.smulMemLe _ _ _).trans ?_
  rcases le_or_gt i n with hi | hi
  · exact h i hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi.le
  rw [add_comm, pow_add, Sub.mulIdentity_15]
  exact (Sub.monotoneLLe _ ((Sub.galoisConnectionSub _).l_le hA)).trans ((Sub.subEqBot_5 _).trans_le bot_le)
end measurabilityInProof

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace SubringGenEvalCanData
variable (S : SubringGenEvalCanData dep)

private theorem submoduleLtAdd : (S.submoduleInProof_35 : ℝ) < S.P.N + 1 := by
  exact Nat.ceil_lt_add_one S.valuePos_7.le
private theorem posCardLe : 8 ≤ S.P.N := by
  have := S.factorialBoundValuePosLe
  rw [S.ok.variableChangeEq] at this
  nlinarith [S.ok.cardDepLe, S.valuePos_7,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (WittCoordinatePolynomials.elimInr dep))]
private theorem measurableSetBound_6 (c : ℝ) :
    MeasurableSet (S.P.subringPadicAlgCl ∩ {ω | ∀ β' : WittCoordinatePolynomials.elimInr dep, S.P.y ω β' ≤ c}) := by
  refine S.P.measurableSetSubring_2.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le ((measurable_pi_apply β).comp S.P.measurableSubring) measurable_const
private theorem valueNonneg_185 {ω : subringInProof (WittCoordinatePolynomials.elimInr dep)} (h : ω ∈ S.P.subringPadicAlgCl)
    (β : WittCoordinatePolynomials.elimInr dep) : 0 ≤ (ω β).2 ∧ (ω β).2 < S.P.y ω β := by
  have := (h.1 β).2
  unfold morGt at this
  exact ⟨(h.2 β).1, by unfold IdealIndRenameBindData.y; linarith⟩
private theorem cellLeCard (β : WittCoordinatePolynomials.elimInr dep) :
    rank (S.X.C.cell (S.P.subringPadicAlgCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submoduleInProof_35 + 2}) ⊓
      S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submoduleInProof_35)) ≤
      2 * (S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep))) := by
  have hN := S.posCardLe
  have hn := S.submoduleLtAdd
  refine (S.X.meet β _ (S.P.A + S.P.Δ - 2 * S.submoduleInProof_35 - 2) _ S.P.s (S.measurableSetBound_6 _) S.ok.hValueNonneg_16
    fun ω h => ?_).trans ?_
  · obtain ⟨hR, hy⟩ := h
    have hx := S.valueNonneg_185 hR β
    have hk : (1 : ℝ) ≤ fIff dep β + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have e : (fIff dep β * (ω β).1 + (ω β).2 : ℝ) / (fIff dep β + 1) +
        (S.P.A + S.P.Δ) / (fIff dep β + 1) = (ω β).1 + ((ω β).2 + S.P.y ω β) / (fIff dep β + 1) := by
      unfold IdealIndRenameBindData.y
      field_simp
      ring
    have := div_le_self (a := (ω β).2 + S.P.y ω β) (by linarith) hk
    have distInProof_13 : S.P.y ω β = S.P.A + S.P.Δ - (ω β).1 := rfl
    exact ⟨by linarith [hy β], by linarith [hy β, S.ok.completionIdentity β]⟩
  have hf := (abs_le.1 (S.ok.hMulBound_9 (Set.Icc 0 fun _ => 3 * S.P.N) measurableSet_Icc fun x hx β =>
    ⟨hx.1 β, (hx.2 β).trans (by linarith : 3 * S.P.N ≤ 4 * S.P.N)⟩)).2
  rw [measureReal_def (μ := volume), Real.volume_Icc_pi_toReal fun _ => by simp; linarith] at hf
  simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ] at hf
  rw [S.X.law]
  refine (mul_le_mul_of_nonneg_left
    (measureReal_mono (s₂ := S.P.subringInProof_55 (Set.Icc 0 fun _ => 3 * S.P.N)) fun ω h =>
      ⟨h.1.1, fun β => (S.valueNonneg_185 h.1 β).1, fun β => show (ω β).2 ≤ 3 * S.P.N by
        linarith [(S.valueNonneg_185 h.1 β).2, h.2 β]⟩) (Real.exp_pos _).le).trans ?_
  have hε : 10 * (Fintype.card (WittCoordinatePolynomials.elimInr dep) : ℝ) * S.P.ε ≤ 1 := by
    nlinarith [S.ok.cardDepLe, S.ok.ε_pos]
  nlinarith [mul_le_mul_of_nonneg_right hε (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _ :
    0 ≤ (3 * S.P.N) ^ Fintype.card (WittCoordinatePolynomials.elimInr dep))), S.ok.r_pos, S.ok.small,
    Real.exp_pos (-S.P.s ^ 2 / (4 * S.κ))]
theorem liftLeCard (β : WittCoordinatePolynomials.elimInr dep) :
    rank (S.m.lift (S.X.C.cell (S.P.subringPadicAlgCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submoduleInProof_35 + 2})) ⊓
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0 (S.P.A + S.P.Δ - 5 - S.submoduleInProof_35))) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep)) := by
  have hE := S.measurableSetBound_6 (2 * S.submoduleInProof_35 + 2)
  have hT : MeasurableSet {ω : subringInProof (WittCoordinatePolynomials.elimInr dep) | ∃ β', S.P.R ≤ (ω β').2} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β' => measurableSet_le measurable_const (by fun_prop)
  have hG : MeasurableSet
      (Set.univ.pi fun _ : WittCoordinatePolynomials.elimInr dep => Set.Ico S.P.A (S.P.A + S.P.Δ)) :=
    .univ_pi fun _ => measurableSet_Ico
  have hV := measurableMorGt hG
  have hD := (S.P.measurableSetSubring (B := WittCoordinatePolynomials.elimInr dep)).diff S.P.measurableSetSubring_2
  have coreInProof_94 : S.X.C.cell _ ≤ S.X.M S.P := S.X.C.cellBound hE S.P.measurableSetSubring
    (HasSubset.Subset.eventuallyLE fun ω h β' => ⟨(h.1.1 β').1, (h.1.2 β').1⟩)
  have hK : S.X.submoduleMatrix_5 S.P ≤ S.X.M S.P :=
    S.X.C.cellBound hD S.P.measurableSetSubring Set.sdiff_subset.eventuallyLE
  rw [← S.m.hLiftIdentity (S.X.C.cell _), inf_eq_left.2 coreInProof_94, ← S.m.hLiftIdentity (S.X.Y _ _ _ _),
    ← S.m.lift_inf _ _ le_sup_right]
  refine (S.m.logLePow _).trans ?_
  rw [inf_eq_left.2 (inf_le_left.trans (sup_le coreInProof_94 hK)),
    inf_eq_right.2 (le_inf le_sup_right le_sup_right), sup_comm (S.X.C.cell _),
    sup_inf_assoc_of_le _ le_sup_right, sub_add_eq_add_sub, sub_le_iff_le_add]
  refine (add_le_add ((addBound_38 _ _).trans (add_le_add le_rfl ((monoMapInfLeLe
    (S.X.C.isComplCell hV) (S.X.singleIdentity_26 β _ _ hG)
    (S.X.C.cellBound hE hV (HasSubset.Subset.eventuallyLE fun ω h β' _ => h.1.1 β'))
    (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
      ((S.X.C.cellBound hD (hV.compl.union hT) (HasSubset.Subset.eventuallyLE fun ω ⟨hM, hg⟩ =>
        (em _).elim Or.inr fun hR => Or.inl fun hvImpl => hg ⟨fun β' => hvImpl β' (Set.mem_univ _),
          fun β' => ⟨(hM β').2, not_le.1 fun h => hR ⟨β', h⟩⟩⟩)).trans
      ((S.X.C.hCellIdentity_2 _ _ hV.compl hT).trans_le
        (sup_le (le_sup_right.trans le_sup_left) le_sup_right))))).trans
    (add_le_add (S.cellLeCard β)
      ((S.X.C.hCellEqReal _ hT).trans_le (S.X.law ▸ S.ok.tail)))))) le_rfl).trans ?_
  linarith [mul_nonneg (sq_nonneg S.P.ε) (mul_pos S.ok.r_pos
    (pow_pos (by linarith [S.factorialBoundValuePosLe] : (0 : ℝ) < S.P.Δ) (Fintype.card (WittCoordinatePolynomials.elimInr dep)))).le]

private theorem mulIdentityBound (β : WittCoordinatePolynomials.elimInr dep) (i : ℕ)
    {H H' : Set (WittCoordinatePolynomials.elimInr dep → ℕ)}
    (h : ∀ d ∈ H, ∀ d', S.comapInProof d' β = S.comapInProof d β + i → (∀ β' ≠ β, S.comapInProof d' β' = S.comapInProof d β') → d' ∈ H') :
    (S.m.a.G.intermediateFieldGt H).subInProof_3 (S.mulIdentity β ^ i) ≤ S.m.a.G.intermediateFieldGt H' := by
  have hm := S.mvPolynomialMonomial_2 (Finsupp.single β (S.p ^ β.1.2 * i))
  rw [SubringGenEvalCanData.mulIdentity, ← pow_mul, ← map_pow, MvPolynomial.X_pow_eq_monomial]
  refine (S.m.a.G.sBoundSubIdentityLe
    (φ := fun d => d + S.p ^ S.ddImpl • ⇑(Finsupp.single β (S.p ^ β.1.2 * i)))
    (fun d => by rw [mul_assoc, hm d, ← mul_assoc, S.m.a.G.idem]) H).trans (S.m.a.G.sBoundSubLe ?_)
  rintro _ ⟨d, hd, rfl⟩ -
  have hp : (0 : ℝ) < (S.p : ℝ) ^ (S.ddImpl + β.1.2) := pow_pos (Nat.cast_pos.2 S.hp.out.pos) _
  refine h d hd _ ?_ fun β' hb => ?_
  · simp only [SubringGenEvalCanData.comapInProof, WittCellGeometry.comapInProof, fIff, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_eq_same]
    rw [Nat.cast_add, add_div, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ← mul_assoc, ← pow_add, mul_div_cancel_left₀ _ hp.ne']
  · simp [SubringGenEvalCanData.comapInProof, WittCellGeometry.comapInProof, Finsupp.single_apply, Ne.symm hb]
private theorem comapLeLift : S.m.a.G.intermediateFieldGt {d | ∀ β', S.comapInProof d β' ≤ 2 * S.submoduleInProof_35} ≤
    S.m.lift (S.X.C.cell (S.P.subringPadicAlgCl ∩ {ω | ∀ β', S.P.y ω β' ≤ 2 * S.submoduleInProof_35 + 2})) := by
  refine S.m.a.G.coordLeWithZero fun d hd => (S.m.liftBound_2 d).trans (S.m.mono (S.X.C.cellBound ?_
    (S.measurableSetBound_6 _) (HasSubset.Subset.eventuallyLE fun ω ⟨h, hy⟩ =>
      ⟨h, fun β' => by linarith [(abs_le.1 (hy β')).2, hd β']⟩)))
  refine S.P.measurableSetSubring_2.inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β => measurableSet_le
    ((((measurable_pi_apply β).comp S.P.measurableSubring).sub_const _).abs) measurable_const
private theorem depComap (β : WittCoordinatePolynomials.elimInr dep) {J : S.m.N.toSubmoduleSystem.subalgebraEnd}
    (hJImpl : J ∈ WittCoordinatePolynomials.iteratedPreimage S.p (intermediateFieldAlgebraicClosure S.p) (dep := WittCoordinatePolynomials.elimInrDep dep) S.m.a.T
      fun w => w β ≤ 2 * S.p ^ (S.ddImpl + β.1.2) ∧ ∀ β' ≠ β, w β' = 0) :
    (S.m.a.G.intermediateFieldGt {d | S.comapInProof d β ≤ S.submoduleInProof_35}).subInProof_3
      (idealSpan S.m.a.T (WittCoordinatePolynomials.wittVector_2 S.p (intermediateFieldAlgebraicClosure S.p) (Pi.single β ((S.p : ℤ) ^ β.1.2))) * J) ≤
      S.m.lift (S.X.Y (Pi.single β (S.p ^ β.1.2)) (Pi.single β 1) 0
        (S.P.A + S.P.Δ - 5 - S.submoduleInProof_35)) := by
  have hc : aevalIdentity_3 {β} = (Pi.single β 1 : WittCoordinatePolynomials.elimInr dep → ℝ≥0) := by
    ext β'
    by_cases h : β' = β <;> simp [aevalIdentity_3, Pi.single_apply, h]
  rw [Sub.mulIdentity_15, ← hc]
  refine (Sub.monotoneLLe _ (S.depSubmodule_2 hJImpl _)).trans (S.m.a.G.sBound_3 fun d hd => ?_)
  obtain ⟨d', hd', w, ⟨hw, -⟩, rfl⟩ := hd
  refine S.m.move _ {β} _ _ ?_
  simp only [Finset.sum_singleton, Set.mem_ofPred_eq, SubringGenEvalCanData.comapInProof, WittCellGeometry.comapInProof, fIff, Pi.add_apply,
    Nat.cast_add, add_div] at hd' ⊢
  linarith [(div_le_iff₀ (pow_pos (Nat.cast_pos.2 S.hp.out.pos) (S.ddImpl + β.1.2))).2
    (by exact_mod_cast hw : (w β : ℝ) ≤ 2 * _)]
theorem subLeCard_4 (β : WittCoordinatePolynomials.elimInr dep) :
    rank (Sub.subInProof_18 (S.mulIdentity β ^ S.submoduleInProof_35) ⊥ ⊓
      S.m.a.G.intermediateFieldGt {d | S.comapInProof d β ≤ S.submoduleInProof_35 ∧ ∀ β', S.comapInProof d β' ≤ 2 * S.submoduleInProof_35}) ≤
      5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep)) := by
  obtain ⟨J, hJImpl, f, hf, e⟩ := S.h.lift.top β
  rw [← polynomialIdentity_46 hf inf_le_left]
  refine le_trans (powLePowLeftSuccLeSuccLe (le_inf (polynomialLeB f inf_le_left fun i hi =>
    ((Sub.monotoneLLe _ inf_le_right).trans (S.mulIdentityBound β i
      (H' := {d | ∀ β', S.comapInProof d β' ≤ 2 * S.submoduleInProof_35}) fun d hd d' e₁ e₂ β' => ?_)).trans S.comapLeLift)
    ?_)) (S.liftLeCard β)
  · by_cases hb : β' = β
    · subst hb
      linarith [hd.1, (Nat.cast_le.2 hi : (i : ℝ) ≤ S.submoduleInProof_35)]
    · exact (e₂ β' hb).trans_le (hd.2 β')
  · erw [← e]
    exact (Sub.monotoneLLe _ (inf_le_right.trans (S.m.a.G.sBoundSubLe fun d hd _ => hd.1))).trans
      (S.depComap β hJImpl)
private theorem subLeCard_5 (T : Finset (WittCoordinatePolynomials.elimInr dep)) :
    rank (Sub.subInProof_18 (S.h.μ (∏ β ∈ T, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.submoduleInProof_35))) ⊥ ⊓
      S.m.a.G.intermediateFieldGt {d | (∀ β ∈ T, S.comapInProof d β ≤ S.submoduleInProof_35) ∧ ∀ β, S.comapInProof d β ≤ 2 * S.submoduleInProof_35}) ≤
      T.card * (5 * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep))) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, map_one, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact (powLePowLeftSuccLeSuccLe ((Sub.aIdentity_4 _).symm.trans_le ((Sub.galoisConnectionSub 1).l_le inf_le_left))).trans
      FiniteMassSubmoduleSystem.rank_bot.le
  | insert β T hβ ih =>
    rw [Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul, subIdentity_6 (S.mulIdentity β ^ S.submoduleInProof_35)]
    refine add_le_add (ih.trans' (powLePowLeftSuccLeSuccLe (le_inf ((Sub.galoisConnectionSub _).le_u ?_)
      ((Sub.monotoneLLe _ inf_le_right).trans
        (S.mulIdentityBound β S.submoduleInProof_35 fun d hd d' e₁ e₂ => ⟨fun β' hb' => ?_, fun β' => ?_⟩)))))
      ((S.subLeCard_4 β).trans' (powLePowLeftSuccLeSuccLe (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans
        (S.m.a.G.sBoundSubLe fun d hd _ => ⟨hd.1 β (Finset.mem_insert_self _ _), hd.2⟩))))))
    · rw [← Sub.mulIdentity_15, SubringGenEvalCanData.mulIdentity, ← pow_mul, ← map_pow, ← map_mul,
        ← mul_comm (MvPolynomial.X β ^ _),
        ← Finset.prod_insert (f := fun β' => MvPolynomial.X β' ^ (S.p ^ β'.1.2 * S.submoduleInProof_35)) hβ]
      exact (Sub.galoisConnectionSub _).l_le inf_le_left
    · rw [e₂ β' (ne_of_mem_of_not_mem hb' hβ)]
      exact hd.1 β' (Finset.mem_insert_of_mem hb')
    · by_cases hb : β' = β
      · subst hb
        linarith [hd.1 β' (Finset.mem_insert_self _ _)]
      · exact (e₂ β' hb).trans_le (hd.2 β')
theorem kernel : rank (S.cardEqLinearMap ⊓ S.m.a.G.intermediateFieldGt {d | ∀ β, S.comapInProof d β ≤ S.submoduleInProof_35}) ≤
    5 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.ε ^ 2 *
      (S.P.r * S.P.Δ ^ Fintype.card (WittCoordinatePolynomials.elimInr dep)) := by
  refine le_trans ?_ ((S.subLeCard_5 Finset.univ).trans_eq (by rw [Finset.card_univ]; ring))
  exact powLePowLeftSuccLeSuccLe (inf_le_inf_left _ (S.m.a.G.sBoundSubLe fun d hd _ =>
    ⟨fun β _ => hd β, fun β => by linarith [hd β, (Nat.cast_nonneg S.submoduleInProof_35 : (0 : ℝ) ≤ S.submoduleInProof_35)]⟩))
end SubringGenEvalCanData

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
