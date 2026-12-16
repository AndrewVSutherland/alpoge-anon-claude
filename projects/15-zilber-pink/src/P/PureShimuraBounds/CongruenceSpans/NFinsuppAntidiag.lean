import P.PureShimuraBounds.CongruenceSpans.SubringCondition
import P.PureShimuraBounds.CongruenceSpans.FinsuppAntidiagMemFinsuppAntidiag
import P.PureShimuraBounds.ZariskiClosureBounds.PriorityExample
import P.PureShimuraBounds.ZariskiClosureBounds.MatrixEqSpan
set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.M.EvalMonomialProdPUnitTheory
open MvPolynomial Finset PureShimuraBounds.K PureShimura PureShimura.GradedRingModels

variable {κ ι μ : Type} [Fintype κ] [Fintype ι] [Fintype μ] {R : ℕ}
def E (e : μ → κ →₀ ℕ) (v : μ → ℂ) (w : κ → ℂ) : ℂ := ∑ m, v m * ∏ i, w i ^ e m i
theorem evalIdentity_400 (e : μ → κ →₀ ℕ) (v : μ → ℂ) (w : κ → ℂ) : eval w (∑ m, monomial (e m) (v m)) = E e v w := by
  simp only [E, map_sum, eval_monomial, Finsupp.prod_pow]
variable {Y : (κ → ℂ) → Prop} {P : ι → ι → MvPolynomial (LstSubgroupCondition.ι ℂ ((κ → ℂ) × ℂ)) ℂ}
variable (Y P) in
def subfieldInProof_2 (e : μ → κ →₀ ℕ) (y : κ → ℂ) (l : ι) (v : ι → μ → ℂ) : Prop := (∀ w, Y w → (∃ i, ¬E e (v i) w = 0) ∧
  ∀ i (s : ℂ), s * E e (v l) w = E e (v i) w → E e (v l) w = 0 ∨ ev (w, s) (P i l) = 0) ∧ E e (v l) y = 1
section
variable (coeffEqSign : SubringAddSubmonoidCondition) (b : ContainsSpecialLinearImpl R) (n : Fintype.card κ ≤ R) (d : ElimCardValuationSubringCondition R Y) (p : ∀ i l, matrixInProof_9 R (P i l))
include coeffEqSign b n d p
theorem inrLeCard : ElimCardValuationSubringCondition (A 9 R) fun a : Unit × (κ → ℂ) => Y a.2 ∧ ∀ i l, ∃ t : ℂ, ¬ev (a.2, t) (P i l) = 0 := by
  have := SubringEqvCondition.sAImpl coeffEqSign b
  have : mulIdentity (sAImpl b) (Fintype.card κ) 0 := ⟨n⟩
  have := (logDet.subringLinearMap (s := sAImpl b) d).comp
  have := fun i l => (valuationSubringInProof.subringLinearMap (K := ℂ) (s := sAImpl b) (f := fun a : (κ → ℂ) × ℂ => ev a (P i l)) fun _ => ⟨_, p i l, fun _ => rfl⟩).comp
  exact aMembership_2 (sAImpl b) 9
theorem hasDerivAtGtEval (n' : Fintype.card ι ≤ R) (n'' : Fintype.card μ ≤ A 1 R) {e : μ → κ →₀ ℕ} (he : ∀ m i, e m i ≤ R) {y : κ → ℂ} (hy : MvPolynomialMatrixCondition ℂ (A 12 R) y)
    (l i : ι) : ElimCardValuationSubringCondition (A 40 R) fun a : (κ → ℂ) × ℂ => ∃ v, subfieldInProof_2 Y P e y l v ∧ a.2 = E e (v i) a.1 := by
  have := SubringEqvCondition.sAImpl coeffEqSign b
  have : mulIdentity (sAImpl b) (Fintype.card κ) 0 := ⟨n⟩
  have : mulIdentity (sAImpl b) (Fintype.card ι) 0 := ⟨n'⟩
  have : mulIdentity (sAImpl b) (Fintype.card μ) 1 := ⟨n''⟩
  have : ∀ m i, mulIdentity (sAImpl b) (e m i) 0 := fun m i => ⟨he m i⟩
  have : CsImpl ℂ (sAImpl b) y 12 := ⟨hy⟩
  have := (logDet.subringLinearMap (s := sAImpl b) d).comp
  have := fun i l => (valuationSubringInProof.subringLinearMap (K := ℂ) (s := sAImpl b) (f := fun a : (κ → ℂ) × ℂ => ev a (P i l)) fun _ => ⟨_, p i l, fun _ => rfl⟩).comp
  have := valuationSubringInProof.comp₂ (g := E e) (inferInstance : valuationSubringInProof ℂ (sAImpl b) (fun a : (μ → ℂ) × (κ → ℂ) => ∑ m, a.1 m * ∏ i, a.2 i ^ e m i) _)
  unfold subfieldInProof_2
  exact aMembership_2 (sAImpl b) 40
end
theorem zMemQ {z : ℂ} (h : IsAlgebraicSubringCondition R z) : z ∈ Q := mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective
  (h.imp fun _ h => ⟨h.1, h.2.2.2⟩))
theorem lift {P : MvPolynomial (LstSubgroupCondition.ι ℂ ((κ → ℂ) × ℂ)) ℂ} (h : matrixInProof_9 R P) :
    ∃ P₀ : MvPolynomial ((κ × Unit) ⊕ Unit) Q, ∀ w t, ev (w, t) P = aeval (mvPolynomialEqAeval w t) P₀ :=
  (natDegreeEqQ (κ := (κ × Unit) ⊕ Unit) (P := P) fun m => zMemQ (h.2 m)).imp fun _ e w t => .trans (congrArg (eval · P) (funext fun i => by
    cases i <;> rfl)) (e (mvPolynomialEqAeval w t))
theorem ringHomBound {ξ y w : κ → ℂ} {χ : Finset (κ →₀ ℕ)} {e : μ → κ →₀ ℕ} {l : ι} (p : ∀ i l, matrixInProof_9 R (P i l))
    (pt' : ∀ w, Y w ↔ (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) ∧ ∀ P : MvPolynomial κ Q, aeval ξ P = 0 → aeval w P = 0)
    (a : Y y) (ay : ∀ i, y i ∈ Q) (h : ∀ i, ∃ t : ℂ, ¬ev (y, t) (P i l) = 0) (c : Y w) (i : ι) :
    {t | ∃ v, subfieldInProof_2 Y P e y l v ∧ t = E e (v i) w}.Countable := by
  obtain ⟨k, k1Impl, k2Impl, k3⟩ := logLeFinrank w
  choose P₀ hP using fun i => lift (p i l)
  choose t ht using h
  have D : ∀ x i, eval x (aeval (Sum.elim (X ·.1) fun _ => C (t i)) (map (algebraMap Q ℂ) (P₀ i))) = aeval (mvPolynomialEqAeval x (t i)) (P₀ i) := fun x i =>
    (comp_aeval_apply _ (aeval x) _).trans ((aeval_map_algebraMap ℂ _ _).trans (congrArg (aeval · _) (funext fun i => by cases i <;> simp [mvPolynomialEqAeval])))
  refine k3.mono ?_
  rintro s ⟨v, ⟨u, u1⟩, hs⟩ V kV
  rw [hs, ← evalIdentity_400]
  refine traceLeMul pt' (v := fun i => ∑ m, monomial (e m) (v i m)) (P := ∏ i, aeval (Sum.elim (X ·.1) fun _ => C (t i)) (map (algebraMap Q ℂ) (P₀ i)))
    (l := l) (fun w a => by simpa only [evalIdentity_400] using (u w a).1) (fun x a b z i => ?_) a ay ((evalIdentity_400 ..).trans u1) (by
      rw [map_prod]; exact prod_ne_zero_iff.2 fun i _ => by rw [D, ← hP]; exact ht i) c k1Impl k2Impl V kV i
  rw [map_mul, map_prod, evalIdentity_400] at z
  rw [evalIdentity_400, evalIdentity_400]
  exact vanishingIdealIff b ((hP i _ _).symm.trans (((u x a).2 i _ (div_mul_cancel₀ _ (right_ne_zero_of_mul z))).resolve_left (right_ne_zero_of_mul z)))
    (D x i ▸ prod_ne_zero_iff.1 (left_ne_zero_of_mul z) i (mem_univ i))

theorem oneIdentity_53 (coeffEqSign : SubringAddSubmonoidCondition) (analyticAtEqDet : ContainsSpecialLinearElimCard) (rtImpl : SubringContainsSpecialLinear_6) {F : ℕ → ℕ} (g : submoduleCompletion F) (en : GeneralPositionMatrixCondition F) : CardGeneralPositionCondition (casesZero F) := fun T m R m0 ι _ u ξ j mulOneEnd n' subgroupInProof_126 hu nz => by
  classical
  have up : ∀ {R'}, R ≤ R' → modelInProof_2 m R' := fun l => ⟨m0.1.trans l, m0.2.1.trans l, m0.2.2.1.trans l, m0.2.2.2.1.trans l, m0.2.2.2.2.1.trans l,
    P.eqvAddSubmonoid m0.2.2.2.2.2 l⟩
  obtain ⟨b, n, -, -, -, d⟩ := m0
  have bAImpl := fun k => b.trans (AckLeAckLtAckRightTheory.rBound_3 k R)
  have c1 : ∀ k, contDiffAtEqFderiv ℂ (m.κ → ℂ) ≤ A k R := fun k => (Fintype.card_congr (Equiv.prodPUnit _)).trans_le (n.trans (AckLeAckLtAckRightTheory.rBound_3 k R))
  have ez : ∀ x (P : MvPolynomial m.κ AlgebraicNumbersImpl), T.ev x (aeval m.z P) = aeval (inlEqPow m x) P := fun x => comp_aeval_apply _ _
  have pt' : ∀ w, w ∈ Set.range (inlEqPow m) ↔ (∃ c ∈ m.χ, ∀ i ∈ c.support, w i ≠ 0) ∧
      ∀ P : MvPolynomial m.κ Q, aeval (inlEqPow m ξ) P = 0 → aeval w P = 0 := fun w =>
    ((exists_congr fun _ => eq_comm).trans (m.pts w)).trans (and_congr_right' (forall_congr' fun P => by rw [← ez, map_eq_zero_iff _ subgroupInProof_126]))
  choose P p1 p2 p3Impl using fun i l => (hu i).2.2 l ()
  choose U hU using fun i => (Algebra.adjoin_range_eq_range_aeval AlgebraicNumbersImpl m.z).le ((m.full _).1 (hu i).1)
  replace hU : ∀ x i, T.ev x (u i) = aeval (inlEqPow m x) (U i) := fun x i => (congrArg _ (hU i).symm).trans (ez x _)
  obtain ⟨_, ⟨⟨x₀, rfl⟩, y2⟩, hRLeY⟩ := (analyticAtEqDet Unit (m.κ → ℂ) _ (bAImpl 9) (Nat.zero_le _) (c1 9) _ (inrLeCard coeffEqSign b n d p1) () () _ ⟨⟨ξ, rfl⟩, p3Impl⟩).1
  rw [AckLeAckLtAckRightTheory.addIdentity_4] at hRLeY
  have maxInProof := rtImpl.1 Unit (m.κ → ℂ) _ (bAImpl _) (Nat.zero_le _) (c1 _) () _ (fun i => Empty.elim i) hRLeY
  rw [AckLeAckLtAckRightTheory.addIdentity_4] at maxInProof
  have ofRealInv : ∀ i, inlEqPow m x₀ i ∈ Q := fun i => zMemQ (maxInProof (i, ()))
  obtain ⟨l, analyticAtInProof⟩ := nz x₀
  obtain ⟨c, hc⟩ : ∃ c : AlgebraicNumbersImpl, (c : ℂ) * T.ev x₀ (u l) = 1 := ⟨⟨_, inv_mem (by
    rw [hU]; exact (aeval_algebraMap_apply ℂ (fun i => (⟨_, ofRealInv i⟩ : Q)) (U l)).symm ▸ Subtype.property _)⟩, inv_mul_cancel₀ analyticAtInProof⟩
  have c0 := left_ne_zero_of_mul_eq_one hc
  have hvImpl : ∀ x i, E Subtype.val (fun a : finsuppAntidiag univ j => c * (map (algebraMap AlgebraicNumbersImpl ℂ) (U i)).coeff a) (inlEqPow m x) = c * T.ev x (u i) := fun x i => by
    rw [hom (P := map (algebraMap AlgebraicNumbersImpl ℂ) (U i)) (w := inlEqPow m x) (c := T.ev x (u i)) (j := j) fun s s0 => by
      rw [eval_map, ← aeval_def, show (fun i => s * inlEqPow m x i) = inlEqPow m (Units.mk0 s s0 • x) from
        funext fun i => ((m.z1Impl i _ x).trans (congrArg (· * _) (pow_one s))).symm, ← hU]
      exact (hu i).2.1 _ x, mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  have un : subfieldInProof_2 (· ∈ Set.range (inlEqPow m)) P Subtype.val (inlEqPow m x₀) l
      fun i (a : finsuppAntidiag univ j) => c * (map (algebraMap AlgebraicNumbersImpl ℂ) (U i)).coeff a := by
    refine ⟨?_, (hvImpl _ _).trans hc⟩
    rintro _ ⟨x, rfl⟩
    simp only [hvImpl]
    refine ⟨(nz x).imp fun _ => mul_ne_zero c0, fun i s e => or_iff_not_imp_left.2 fun z => ?_⟩
    obtain ⟨P₀, hP⟩ := lift (p1 i l)
    obtain ⟨N, H, h⟩ := spec m.z (u i) (u l) P₀
    have z' := right_ne_zero_of_mul z
    have := h _ z'
    rw [(map_eq_zero_iff _ subgroupInProof_126).1 ((h _ ((map_ne_zero_iff _ subgroupInProof_126).2 fun e => z' (by rw [e, map_zero]))).trans
      (mul_eq_zero_of_right _ ((hP _ _).symm.trans (p2 i l)))), map_zero] at this
    rw [hP, eq_div_of_mul_eq z e, mul_div_mul_left _ _ c0]
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ z')
  refine ⟨c, fun e => c0 (congrArg Subtype.val e), fun i => ?_⟩
  have r := ((analyticAtEqDet (m.κ → ℂ) ℂ _ (bAImpl 40) (c1 40) (K.P.starIdentity (bAImpl 40) (k := 1)) _ (hasDerivAtGtEval coeffEqSign b n d p1 n' ((box j).2.trans ((AckLeAckLtAckRightTheory.derivIdealSheafIterate_pow_le (by omega) (by omega)).trans
    (AckLeAckLtAckRightTheory.powBoundUnfold (k := 1) b))) (fun a i => ((box j).1 a i).trans mulOneEnd) maxInProof l i) () _ _ ⟨_, un, (hvImpl ξ i).symm⟩).2
      (ringHomBound p1 pt' ⟨x₀, rfl⟩ ofRealInv (y2 · l) ⟨ξ, rfl⟩ i)).1
  rw [AckLeAckLtAckRightTheory.addIdentity_4] at r
  have f : ∀ x, x ≤ F x := fun x => (AckLeAckLtAckRightTheory.rBound_3 9 x).trans (g.le x)
  have l1 := (AckLeAckLtAckRightTheory.rBound_3 (2 + 40) R).trans (f _)
  obtain ⟨S, s1, s2⟩ := ((en T m _ (up l1) (c • u i)).2 ((en T m _ (up (AckLeAckLtAckRightTheory.rBound_3 _ R)) _).1 ξ subgroupInProof_126 (by rw [map_smul]; exact r))).2.2.1 j (mulOneEnd.trans l1)
    (fun s x => by
      show T.ev _ _ = _ * T.ev _ _
      rw [map_smul, map_smul, mul_smul_comm]; exact congrArg _ ((hu i).2.1 s x)) fun γ a => by rw [map_smul, (hu i).1 γ a]
  refine ⟨S, AckLeAckLtAckRightTheory.matrixInProof_46 s1 (((g.mono.iterate 2 (powBoundInProof_5 g (n := 5) (by omega) R)).trans_eq (Function.iterate_add_apply F 2 5 R).symm).trans
    (Function.monotone_iterate_of_id_le f (by omega : 2 + 5 ≤ 99) R)), s2⟩
end PureShimuraBounds.M.EvalMonomialProdPUnitTheory
