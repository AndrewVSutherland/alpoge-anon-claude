import P.PadicFrobeniusMethod.WeightSupportedMatrices.ToSubringF
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveInputBounds.NatAbsLeMul
import P.PadicFrobeniusMethod.EffectiveInputBounds.SubalgebraCondition
import P.PadicFrobeniusMethod.EffectiveInputBounds.MvPolynomialTop
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.TrdegOverCondition
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.submoduleInProof_18 PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.PadicFrobenius.K Filter
open PureShimura.PadicFrobenius.A hiding eNNRealLeMul
section
variable {T x y : ℝ} {a b c : ℕ} (h : 2 ≤ T)
include h
end
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D C p}
theorem fibElimBound (ty : MvPolynomialTopCondition_4) (nat : MvPolynomialTopCondition_9) (idealIdentity : MvPolynomialTopCondition_6) (auImpl : ChevalleyGroups.MvPolynomialTopCondition_3) : SubalgebraCondition_9 := by
  intro S fib _ elimBound _ fb red natIdealIdentity selGrp valuationInProof_5 subringSubmoduleMatrix selInProof_2 hgt valuationIdentity_10 valuationBound_5 D selImpl hcAnd g ζ z
  obtain ⟨c1, -, h1⟩ := mvPolynomialTop_2 ty nat idealIdentity fb auImpl elimBound red D _ g selImpl
  obtain ⟨ofNatCond_2, -, h5⟩ := natIdealIdentity D _ g selImpl
  obtain ⟨dvdRflAlg, -, h6Impl⟩ := selGrp D _ g selImpl
  obtain ⟨c2, h2⟩ := hgt D g selImpl (valuationInProof_5 D selImpl hcAnd)
  obtain ⟨c3Impl, m, h3⟩ := valuationIdentity_10 g.tosubmoduleInProof_7
  have existsCastSubmatrix := g.addGtCard.2.2.2
  have := existsCastSubmatrix.fin.2.1
  choose n normIff c toAffinePoint r genIdentity h0 using fun a : matrixInProof_3.DomIsDomainIsUnitSubringData (S.C D) g.s g.K₁ g.N₀ => PureShimuraBounds.EffectiveWitnesses.expBound_7 (fib g.tosubmoduleInProof_7 a z)
  choose ofNatCond hColIdentityEqDivEqMulInv h4 using fun n => (valuationBound_5 n).ex
  obtain ⟨c₀, hc⟩ := PureShimuraBounds.EffectiveWitnesses.matrixGtUpperBounds_2 (S := (PureShimuraBounds.EffectiveWitnesses.IsOpenIsConnectedCondition S D).depGt ((PureShimuraBounds.Y.subringInProof_5 D).depGt ((PureShimuraBounds.Y.subringInProof_5 g).depGt (PureShimuraBounds.Y.subringInProof_5 ζ)))) existsCastSubmatrix.fin.1 (fun a => ((c a + c2 + 2) * (c3Impl + 1) + 1) * ofNatCond (Fintype.card (Option (Fin (n a)) ⊕ Fin m)) +
    ((c1 + ofNatCond_2 + dvdRflAlg).factorial + 0) + 1 + c3Impl * c a) fun _ m => PureShimuraBounds.EffectiveWitnesses.subringInProof_201 (g := g) m
  refine ⟨c₀, fun y k η U t B i ho ge de prodEvalIdentity => ?_⟩
  obtain ⟨a, measureInProof_2, x, F, o⟩ := existsCastSubmatrix.gen y i.1
  replace hc := hc ⟨a, measureInProof_2, rfl⟩
  obtain ⟨k', b1Impl, b2Impl, b3Impl, b4Impl⟩ := h0 a x y F k η o i ho
  obtain ⟨L, l1, l2Impl⟩ := h2 a measureInProof_2 x y F k η U t B o i ho ge de prodEvalIdentity
  obtain ⟨q, q1Impl, q2Impl, Λ, -, q0, q3Impl⟩ := subringSubmoduleMatrix D g.tosubmoduleInProof_7 F y (matrixMvPolynomial_5.2 ⟨i.1, (a.fr _ _ _ o).2.1⟩) U t ge
  obtain ⟨_, -, existsIsUnitFactorial⟩ := g.hH.1.matrixSubring_3
  have γ := (existsIsUnitFactorial _ le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).1
  have hValuePos_3 := ho.1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, Module.finrank ℚ k + η + B + 2 = T := ⟨_, rfl⟩
  have d0 := fun n : ℕ => n.cast_nonneg (α := ℝ)
  obtain ⟨t1, t2, t3Impl⟩ : 2 ≤ T ∧ (Module.finrank ℚ k : ℝ) ≤ T ^ 1 ∧ η + 1 ≤ T ^ 1 := by
    have := d0 B; have := d0 (Module.finrank ℚ k); rw [pow_one]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  rw [hT] at l1 ⊢
  have univPiFinset := t1.trans_eq (pow_one T).symm
  have e1 : (Module.finrank ℚ k' : ℝ) ≤ T ^ (c a + 1) := (by exact_mod_cast b3Impl : _ ≤ (c a : ℝ) * _).trans (mulLePow_65 t1 (d0 _) t2)
  obtain ⟨k₂, b, hCardEqGcongr, hAddEqBy, hDistEqBy, hValuationEqOne_5, q', q4Impl, q5, q6⟩ := h3 k' (T ^ (c a + c2 + 1)) L Λ q q1Impl b2Impl (xLePow_6 t1 univPiFinset (by omega))
    (fun l i j => TrdegGeneralTypeCondition.le (l1 l i j) (xLePow_6 t1 le_rfl (by omega))) (fun σ u z v => (l2Impl _).1 (selInProof_2 D g selImpl a measureInProof_2 x y F U t σ o ge
      (genIdentity a ((σ.toRingHom.comp x).eqLocus x) fun i => u _ (b4Impl (some i)).1) z ((l2Impl z).2 v))) q2Impl fun z => by
      rw [← l2Impl, ← q3Impl]
      exact exists_congr fun w => and_congr_right fun _ => by
        exact (mulVec_mulVec w q F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.lieInProof_4 q1Impl).1).eq_iff
  have e2 : (Module.finrank ℚ k₂ : ℝ) ≤ T ^ (c3Impl + (c a + 1)) := (by exact_mod_cast hDistEqBy : _ ≤ (c3Impl : ℝ) * _).trans (mulLePow_65 t1 (d0 _) e1)
  let b₀ : Option (Fin (n a)) ⊕ Fin m → ℂ := Sum.elim (fun i => i.elim ζ (x ∘ r a)) b
  have hb : ∀ i, b₀ i ∈ k₂ ∧ TrdegGeneralTypeCondition (T ^ ((c a + c2 + 2) * (c3Impl + 1))) (b₀ i) := Sum.forall.2
    ⟨fun i => ⟨hCardEqGcongr (b4Impl i).1, TrdegGeneralTypeCondition.le (b4Impl i).2 (xLePow_6 t1 (mulLePow_65 t1 (by linarith) t3Impl) (by nlinarith))⟩, fun i => ⟨(hValuationEqOne_5 i).1, TrdegGeneralTypeCondition.le (hValuationEqOne_5 i).2
      (xLePow_6 t1 (powMemS (by positivity) (mvPolynomialIdentity_6 t1 (xLePow_6 t1 e1 (by omega)) le_rfl)) (Nat.mul_le_mul_left _ c3Impl.le_succ))⟩⟩
  obtain ⟨r₀, existsNumberFieldFinrank, tendstoGtAtTop, r1, r2, addBound⟩ := h4 _ k₂ _ (b₀ ∘ (Fintype.equivFin _).symm) hAddEqBy (xLePow_6 t1 univPiFinset (Nat.succ_le_of_lt (by positivity)))
    fun i => hb _
  have mem := fun i => IntermediateField.subset_adjoin ℚ _ (((Fintype.equivFin _).symm.surjective.range_comp b₀).ge ⟨i, rfl⟩)
  have pairIdentity := (c1 + ofNatCond_2 + dvdRflAlg).factorial_pos
  refine ⟨r₀ * _, _, existsNumberFieldFinrank, mul_pos tendstoGtAtTop pairIdentity, mem (.inl none), ?_, ((IntermediateField.finrank_le_of_le_right (sup_le (b1Impl.trans hCardEqGcongr)
    (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hb _).1)))).trans hDistEqBy).trans ((Nat.mul_le_mul_left _ b3Impl).trans
      (mul_assoc c3Impl _ _ ▸ Nat.mul_le_mul_right _ (le_add_self.trans hc))), fun l u v => (r2 l u v).mul_right _, ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact xLePow_6 t1 (mvPolynomialIdentity_6 t1 (xLePow_6 t1 (r1.trans (powMemS (by positivity) (mvPolynomialIdentity_6 t1 (xLePow_6 t1 e2 (by nlinarith)) le_rfl))) le_self_add)
      (xLePow_6 t1 ((Real.log_le_self (d0 _)).trans ((mul_one _).ge.trans (mulLePow_65 t1 one_pos.le (pow_zero T).ge))) le_add_self))
      (le_self_add.trans hc)
  rintro p _ e rfl valuationIdentity_7 fx
  have l : c1 + ofNatCond_2 + dvdRflAlg < p := not_le.1 fun u => valuationIdentity_7 ((mvPolynomialIsHomogeneous.dvd_factorial.2 u).mul_left _)
  obtain ⟨v1, v2⟩ := addBound p e.v fun u => valuationIdentity_7 (u.mul_right _)
  have cjImpl := h6Impl p e rfl (by omega) 1
  simp only [pow_one] at cjImpl
  let A := e.w.V.toSubring ⊓ (IntermediateField.adjoin ℚ (Set.range (b₀ ∘ (Fintype.equivFin _).symm))).toSubring
  have submoduleInProof_8 : ∀ i, b₀ i ∈ A := fun i =>
    ⟨(e.valuationLePow_2 _).2 (by simpa using v1 (Fintype.equivFin _ i)), mem i⟩
  refine (valuationCondition_18 (h1 p e rfl (by omega)) (fun P P' Q' u => ⟨fun v => (((cjImpl P).2 P' u).1 P Q' v).1 coprimeOneLeftAdjoinIff, ((cjImpl P).2 P' u).2.2.1⟩)
    (fun P h b u => ((h5 p e rfl (by omega)).2 P h b u).2.2.2.1) measureInProof_2 o _ (fun z u => ⟨fx z u, v2 (fun i => fx _ (mem _)) z u⟩)
    (genIdentity a (A.comap x) fun i => submoduleInProof_8 (.inl (some i))) (monoPowLePowLeft (Subring.closure_le.2 (Set.range_subset_iff.2 fun i => submoduleInProof_8 (.inr i))) q4Impl)
    q5).imp_right fun u P b γ' s bs => (u P b γ' s bs).elim fun b' w => ⟨_, b', Λ, w, Set.ext fun w => ?_⟩
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 (γ.lieInProof_4 (adjoinEqTop_4 q4Impl)).1 w
  refine Iff.trans (exists_congr fun u => and_congr_right fun _ => ?_) ((l2Impl w).trans (q6 w).symm)
  exact (mulVec_mulVec u q' F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.lieInProof_4 (adjoinEqTop_4 q4Impl)).1).eq_iff
end PureShimura.PowerSeriesExpansions.TrdegOverCondition
