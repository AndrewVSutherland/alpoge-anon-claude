import P.TranscendenceValuations.ProjectiveEndomorphisms.PairIffCol
import P.TranscendenceValuations.CurveOrbitPoints.PullIsRelPrime
import P.TranscendenceValuations.CurveOrbitPoints.ExistsLift

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.T
open ProjectiveDynamics.K
open FunctionFieldHeights (AlgebraicClosureCarrier SubfieldWittVectorCondition)
open MvPolynomial hiding funext
open Matrix hiding map
open ProjectiveDynamics.FramePlaceDimDimData (subalgebraInProof IsAlgebraicSubfieldCondition IsAlgClosedMvPolynomialCondition_2 AnalyticOnNhdMapsToCondition)
variable {K L : Type} [Field K] [Field L] {N e M : ℕ} {H : ℝ}

theorem IntegralIdentityLogCondition.vandermondeGtDet {v : AbsoluteValue L ℝ} {w : ℝ} (h : IntegralIdentityLogCondition v w) (x y : MvPolynomialCarrier L 1) :
    v (vandermondeGtDet x y) ≤ w * ((⨆ s, v (x s)) * ⨆ s, v (y s)) := by
  have a : ∀ i j, v (x i * y j) ≤ (⨆ s, v (x s)) * ⨆ s, v (y s) := fun i j => (map_mul v _ _).trans_le (mul_le_mul
    (Finite.le_ciSup (fun s => v (x s)) i) (Finite.le_ciSup (fun s => v (y s)) j) (v.nonneg _)
    (Real.iSup_nonneg fun _ => v.nonneg _))
  rw [ProjectiveDynamics.T.vandermondeGtDet, sub_eq_add_neg]
  exact h.add (a 0 1) ((v.map_neg _).trans_le (a 1 0))
theorem aevalIdentityLeAdd_4 (y : Fin M × Fin 4 → MvPolynomialCarrier AlgebraicClosureCarrier 1) (y0Impl : ∀ p, y p ≠ 0) (h : ∀ p, aevalIdentity_28 (y p) ≤ H) :
    aevalIdentity_28 ![∏ j, vandermondeGtDet (y (j, 0)) (y (j, 2)) * vandermondeGtDet (y (j, 1)) (y (j, 3)),
      ∏ j, vandermondeGtDet (y (j, 0)) (y (j, 3)) * vandermondeGtDet (y (j, 1)) (y (j, 2))] ≤ M * (2 + 4 * H) := by
  obtain ⟨L, _, _, j, x, -, e, -⟩ := ProjectiveDynamics.X.existsNumberField_6 (Function.uncurry y) (Function.uncurry y)
  obtain ⟨x, rfl⟩ : ∃ x : Fin M × Fin 4 → MvPolynomialCarrier L 1, y = fun p => j ∘ x p :=
    ⟨fun p i => x (p, i), funext fun p => funext fun i => congrFun e (p, i)⟩
  have a := FinrankIdentityCondition_2 ![∏ l, vandermondeGtDet (x (l, 0)) (x (l, 2)) * vandermondeGtDet (x (l, 1)) (x (l, 3)),
      ∏ l, vandermondeGtDet (x (l, 0)) (x (l, 3)) * vandermondeGtDet (x (l, 1)) (x (l, 2))] x
    (fun p z => y0Impl p (funext fun i => (congrArg j (congrFun z i)).trans (map_zero j))) (fun _ => 1) (2 * M) fun v w a => by
      have b : w ^ (2 * M) * ∏ p, (⨆ s, v (x p s)) ^ 1 = ∏ l : Fin M, w ^ 2 * ∏ k, ⨆ s, v (x (l, k) s) := by
        simp only [pow_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Fintype.prod_prod_type, pow_mul]
      rw [b]
      have k : ∀ a1 a2 a3 a4Impl : Fin 4, (∀ u : Fin 4 → ℝ, ∏ k, u k = u a1 * u a2 * (u a3 * u a4Impl)) →
          v (∏ l, vandermondeGtDet (x (l, a1)) (x (l, a2)) * vandermondeGtDet (x (l, a3)) (x (l, a4Impl))) ≤
            ∏ l : Fin M, w ^ 2 * ∏ k, ⨆ s, v (x (l, k) s) := fun _ _ _ _ e => by
        rw [map_prod]
        refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun l _ => ?_
        rw [map_mul, e]
        exact (mul_le_mul (a.vandermondeGtDet _ _) (a.vandermondeGtDet _ _) (v.nonneg _) ((v.nonneg _).trans (a.vandermondeGtDet _ _))).trans_eq (by ring)
      exact Fin.forall_fin_two.2 ⟨k 0 2 1 3 fun u => by rw [Fin.prod_univ_four]; ring,
        k 0 3 1 2 fun u => by rw [Fin.prod_univ_four]; ring⟩
  refine le_trans (le_of_eq (congrArg aevalIdentity_28 (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))) (((ProjectiveDynamics.X.aevalIdentityEqLogHeight j _).trans_le a).trans
    ((add_le_add_right (Finset.sum_le_card_nsmul _ _ H fun p _ => ?_) _).trans_eq ?_))
  · simp [vandermondeGtDet]
  · simp [vandermondeGtDet]
  · rw [Nat.cast_one, one_mul]
    exact (ProjectiveDynamics.X.aevalIdentityEqLogHeight j _).symm.trans_le (h p)
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
theorem aevalIdentityLeAdd_2 {A B : ModelEmbZetaZetaData AlgebraicClosureCarrier 1} (a : A.IsHomogeneous M) (b : B.IsHomogeneous M)
    (h : ∀ r, eval r A * eval r B = 0 → aevalIdentity_28 r ≤ H) {t t' : MvPolynomialCarrier AlgebraicClosureCarrier 1} (t0 : t ≠ 0) (t1 : t' ≠ 0) (ht : aevalIdentity_28 t ≤ H)
    (ht' : aevalIdentity_28 t' ≤ H) : aevalIdentity_28 ![1, eval t A * eval t' B / (eval t B * eval t' A)] ≤ M * (2 + 4 * H) := by
  have H0 := (ProjectiveDynamics.X.aevalIdentityNonneg_3 t).trans ht
  obtain z | z := eq_or_ne (eval t B * eval t' A) 0
  · rw [z, div_zero, show ![(1 : AlgebraicClosureCarrier), 0] = algebraMap ℚ AlgebraicClosureCarrier ∘ ![1, 0] from
      funext (Fin.forall_fin_two.2 ⟨(map_one _).symm, (map_zero _).symm⟩), ProjectiveDynamics.X.aevalIdentityEqLogHeight]
    refine (elimExactsLe (x := (0 : Unit → ℚ) ^ 0) (Fin.forall_fin_two.2 ⟨.inr ⟨(), .inl (pow_zero _).symm⟩, .inl rfl⟩)).trans ?_
    rw [powEqMul_9, Nat.cast_zero, zero_mul]
    positivity
  have s : ∀ {G : ModelEmbZetaZetaData AlgebraicClosureCarrier 1} {u}, G.IsHomogeneous M → eval u G ≠ 0 → ∃ (c : AlgebraicClosureCarrier) (r : Fin M → MvPolynomialCarrier AlgebraicClosureCarrier 1), c ≠ 0 ∧
      (∀ j, r j ≠ 0 ∧ eval (r j) G = 0) ∧ ∀ t, eval t G = c * ∏ j, vandermondeGtDet t (r j) := fun {G u} g n => by
    obtain ⟨c, α, β, e⟩ := split g
    replace e : ∀ t, eval t G = c * ∏ j, vandermondeGtDet t ![-β j, α j] := fun t =>
      (e t).trans (congrArg _ (Finset.prod_congr rfl fun j _ => by simp [vandermondeGtDet, mul_comm]))
    exact ⟨c, _, fun w => n (by rw [e, w, zero_mul]), fun j => ⟨fun w => n (by
      rw [e, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [w]; simp [vandermondeGtDet]), mul_zero]), by
      rw [e, Finset.prod_eq_zero (Finset.mem_univ j) (sub_eq_zero.2 (mul_comm _ _)), mul_zero]⟩, e⟩
  obtain ⟨c, r, c0, tendstoGtAtTop, e⟩ := s a (right_ne_zero_of_mul z)
  obtain ⟨c', r', c1, r1, e'⟩ := s b (left_ne_zero_of_mul z)
  refine le_of_eq_of_le ?_ (aevalIdentityLeAdd_4 (fun p => ![t, t', r' p.1, r p.1] p.2) (fun ⟨j, k⟩ => ?_) fun ⟨j, k⟩ => ?_)
  · rw [← ProjectiveDynamics.X.aevalIdentityIdentity_74 _ z, ← ProjectiveDynamics.X.aevalIdentityIdentity_74 ![∏ _, _, _] (mul_ne_zero c0 c1)]
    refine congrArg aevalIdentity_28 (funext (Fin.forall_fin_two.2 ⟨(mul_one _).trans ?_, (mul_div_cancel₀ _ z).trans ?_⟩))
    · change _ = c * c' * ∏ j, vandermondeGtDet t (r' j) * vandermondeGtDet t' (r j)
      rw [e, e', Finset.prod_mul_distrib]; ring
    · change _ = c * c' * ∏ j, vandermondeGtDet t (r j) * vandermondeGtDet t' (r' j)
      rw [e, e', Finset.prod_mul_distrib]; ring
  · fin_cases k
    exacts [t0, t1, (r1 j).1, (tendstoGtAtTop j).1]
  · fin_cases k
    exacts [ht, ht', h _ (mul_eq_zero_of_right _ (r1 j).2), h _ (mul_eq_zero_of_left (tendstoGtAtTop j).2 _)]

theorem mapPowMapXEq (F : EncPrimrecCondition K N e) (s : K →+* L) (l : ℕ) : ∀ i, map s ((F.isHomogeneousEqMatrix l).F i) = ((F.map s).isHomogeneousEqMatrix l).F i := by
  induction l with
  | zero => exact fun i => (map_pow _ _ _).trans (congrArg (· ^ 1) (map_X _ _))
  | succ l ih => exact fun i => (map_bind₁ _ _ _).trans (congrArg (bind₁ · _) (funext ih))
theorem distIdentity_6 (F : EncPrimrecCondition K N e) (h : 2 ≤ e) : FramePlaceDimDimData.EncPrimrecCondition e F.F := ⟨h, F.hom, fun _ a => by_contra fun n => F.arithmeticActionNeZero n (funext a)⟩
theorem primeBind [Infinite K] (g : GL (Fin (N + 1)) K) {q : ModelEmbZetaZetaData K N} (h : Prime q) : Prime (bind₁ (EncPrimrecCondition.natDegreeNeEval g).F q) :=
  have a : ∀ u v : GL (Fin (N + 1)) K, u.1 * v.1 = 1 → (bind₁ (EncPrimrecCondition.natDegreeNeEval v).F).comp (bind₁ (EncPrimrecCondition.natDegreeNeEval u).F) = AlgHom.id K _ :=
    fun u v w => AlgHom.ext fun A => MvPolynomial.funext fun y => by
      rw [AlgHom.comp_apply, EncPrimrecCondition.evalIdentity_56, EncPrimrecCondition.evalIdentity_56, EncPrimrecCondition.arithmeticActionIdentity_33, EncPrimrecCondition.arithmeticActionIdentity_33, mulVec_mulVec, w, one_mulVec]; rfl
  (MulEquiv.prime_iff (AlgEquiv.ofAlgHom _ _ (a _ _ g.inv_mul) (a _ _ g.mul_inv))).2 h
def CutOutInWeightImpl (k₀ : Subfield L) (g : GL (Fin 3) L) (p : MvPolynomialCarrier L 2 → Prop) : Prop :=
  ∃ G : ModelEmbZetaZetaData k₀ 2, SubfieldWittVectorCondition G ∧ ∀ y, eval (g.1 *ᵥ y) (map k₀.subtype G) = 0 ↔ p y
variable {k₀ : Subfield L} {g : GL (Fin 3) L}
theorem cutOutInWeightGtFalse : CutOutInWeightImpl k₀ g fun _ => False :=
  ⟨1, (SubfieldWittVectorCondition.totalDegreeEqM (isHomogeneous_one _ _) one_ne_zero).1, fun _ => by simp⟩
theorem CutOutInWeightImpl.instLogDetMax_2 {p q : MvPolynomialCarrier L 2 → Prop} : CutOutInWeightImpl k₀ g p → CutOutInWeightImpl k₀ g q → CutOutInWeightImpl k₀ g fun y => p y ∨ q y := fun ⟨G, a, b⟩ ⟨G', c, d⟩ =>
  ⟨G * G', a.mul c, fun y => by rw [map_mul, map_mul, mul_eq_zero, b, d]⟩
theorem existsCutOutInWeightAeval (den : IsAlgClosedMvPolynomialCondition_2) (mapsToIdentity : AnalyticOnNhdMapsToCondition) [IsAlgClosed K] [IsAlgClosed L] [CharZero L] [Algebra K L] (c : IsAlgebraicSubfieldCondition k₀)
    (f : FunctionFieldHeights.EncPrimrecCondition K 2) (d2 : 2 ≤ f.d)
    (h : ∀ (y : MvPolynomialCarrier L 2) a b, b < a → f.eNNRealIdentity^[a] y = f.eNNRealIdentity^[b] y → ∀ i j, (g.1 *ᵥ y) i / (g.1 *ᵥ y) j ∈ k₀)
    (A : ModelEmbZetaZetaData K 2) (A0Impl : A ≠ 0) (hA : ∀ E, Prime E → E ∣ A → ∃ q m, CurveOrbitUltraproduct.PderivGtCondition f q ∧ E ∣ (f.pow m).pull q) :
    ∃ p, CutOutInWeightImpl k₀ g p ∧ (∀ y, p y → p (f.eNNRealIdentity y)) ∧ ∀ y, aeval y A = 0 → p y := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : EncPrimrecCondition L 2 f.d, Φ.arithmeticActionImpl = f.eNNRealIdentity := ⟨EncPrimrecCondition.map ⟨f.F, f.hom, fun y a => by_contra fun n =>
    f.valueNeZero_29 n (funext a)⟩ (algebraMap K L), funext fun y => funext fun i => eval_map _ _ _⟩
  have h' : ∀ (y : MvPolynomialCarrier L 2) a b, b < a → Φ.arithmeticActionImpl^[a] y = Φ.arithmeticActionImpl^[b] y →
      ∃ (u : L) (x : MvPolynomialCarrier k₀ 2), u ≠ 0 ∧ g.1 *ᵥ y = u • k₀.subtype ∘ x := fun y a b w w' => by
    obtain z | z := eq_or_ne (g.1 *ᵥ y) 0
    · exact ⟨1, 0, one_ne_zero, z.trans (one_smul _ _).symm⟩
    obtain ⟨j, z⟩ := Function.ne_iff.1 z
    exact ⟨_, fun i => ⟨_, h y a b w (hΦ ▸ w') i j⟩, z, funext fun i => (mul_div_cancel₀ _ z).symm⟩
  obtain ⟨F, t, t0, hF⟩ := (Φ.conj g g).sizeBound k₀.subtype (gEqZero.2 fun G m u _ w => by_contra fun n => by
    obtain ⟨y, a, b, differentiableOnIdentity, e, z⟩ := den L _ _ _ (distIdentity_6 Φ d2) _ ((EncPrimrecCondition.natDegreeNeEval g).bindNeZero one_pos
      ((map_ne_zero_iff _ (map_injective k₀.subtype k₀.subtype.injective)).2 n))
    obtain ⟨r, x, tendstoGtAtTop, hx⟩ := h' y a b differentiableOnIdentity e
    obtain ⟨r', x', -, hx'⟩ := h' (Φ.arithmeticActionImpl y) a b differentiableOnIdentity (by
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      exact congrArg _ e)
    rw [← EncPrimrecCondition.conjEqMatrix Φ g g, hx, EncPrimrecCondition.actIdentity] at hx'
    exact z (by rw [EncPrimrecCondition.evalIdentity_56, EncPrimrecCondition.arithmeticActionIdentity_33, hx, mvPolynomialIdentity_13 (u.map _), evalEqAeval, w x ⟨_, x',
      ((eq_inv_smul_iff₀ (pow_ne_zero _ tendstoGtAtTop)).2 hx').trans (smul_smul _ _ _)⟩, map_zero, mul_zero])) fun _ a => a
  replace hF : ∀ y, (F.map k₀.subtype).arithmeticActionImpl (g.1 *ᵥ y) = t • g.1 *ᵥ f.eNNRealIdentity y := fun y => funext fun i => by
    rw [← hΦ, ← EncPrimrecCondition.conjEqMatrix Φ g g]
    exact (congrArg _ (hF i)).trans ((map_mul _ _ _).trans (congrArg (· * _) (eval_C _)))
  have pre : ∀ p, CutOutInWeightImpl k₀ g p → ∀ n, CutOutInWeightImpl k₀ g fun y => ∃ i < n, p (f.eNNRealIdentity^[i] y) := fun p a n => by
    induction n with
    | zero => simpa using cutOutInWeightGtFalse
    | succ n ih =>
      obtain ⟨G, b, b'⟩ := ih
      simp only [Nat.exists_lt_succ_left]
      refine a.instLogDetMax_2 ⟨bind₁ F.F G, (SubfieldWittVectorCondition.totalDegreeEqM (b.2.aeval _ F.hom) (F.bindNeZero f.d_pos b.1)).1, fun y => ?_⟩
      refine Iff.trans ?_ (b' (f.eNNRealIdentity y))
      rw [show map k₀.subtype (bind₁ F.F G) = bind₁ (F.map k₀.subtype).F (map k₀.subtype G) from map_bind₁ _ _ _,
        EncPrimrecCondition.evalIdentity_56, hF, mvPolynomialIdentity_13 (b.2.map _), mul_eq_zero, or_iff_right (pow_ne_zero _ t0)]
  have it : ∀ l, ∃ u : L, ∀ y, (F.map k₀.subtype).arithmeticActionImpl^[l] (g.1 *ᵥ y) = u • g.1 *ᵥ f.eNNRealIdentity^[l] y := fun l => by
    induction l with
    | zero => exact ⟨1, fun y => (one_smul _ _).symm⟩
    | succ l ih => exact ih.elim fun u e => ⟨_, fun y => by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, EncPrimrecCondition.actIdentity, hF, smul_smul]⟩
  have ev : ∀ y (q : ModelEmbZetaZetaData K 2), eval (g.1 *ᵥ y) (bind₁ (EncPrimrecCondition.natDegreeNeEval g⁻¹).F (map (algebraMap K L) q)) = aeval y q := fun y q => by
    rw [EncPrimrecCondition.evalIdentity_56, EncPrimrecCondition.arithmeticActionIdentity_33, mulVec_mulVec, g.inv_mul, one_mulVec, eval_map, aeval_def]
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (A0Impl rfl).elim
  | h₂ A u => exact ⟨_, cutOutInWeightGtFalse, fun _ => id, fun y => (u.map _).ne_zero⟩
  | h₃ A E a pE ih =>
    obtain ⟨p, p1, p2, p3Impl⟩ := ih a fun E' b b' => hA E' b (b'.mul_left _)
    obtain ⟨q, m, ⟨q1Impl, q2Impl, l, analyticAtInProof, s, q3Impl⟩, s', q4Impl⟩ := hA E pE (dvd_mul_right _ _)
    have natDegreeBound : ∀ n (x s : ModelEmbZetaZetaData K 2), (f.pow n).pull q = x * s → ∀ y : MvPolynomialCarrier L 2,
        aeval (f.eNNRealIdentity^[n] y) q = aeval y x * aeval y s := fun n x s e y => by
      rw [← f.powIdentity_22, ← FunctionFieldHeights.EncPrimrecCondition.aevalIdentity_22, e, map_mul]
    have u : (bind₁ (EncPrimrecCondition.natDegreeNeEval g⁻¹).F (map (algebraMap K L) q)).IsHomogeneous (1 * q.totalDegree) :=
      (q2Impl.2.map (algebraMap K L)).aeval _ (EncPrimrecCondition.natDegreeNeEval g⁻¹).hom
    have v := primeBind g⁻¹ (ValuationHeightToolkit.ChowForms.irreducibleAlgebraMap (L := L) q1Impl.irreducible).prime
    obtain ⟨w, hw⟩ := it l
    obtain ⟨r, tendstoGtAtTop, hr⟩ := mapsToIdentity L _ k₀ _ c v (.inr ⟨_, _, distIdentity_6 ((F.map k₀.subtype).isHomogeneousEqMatrix l)
      (d2.trans (Nat.le_self_pow analyticAtInProof.ne' _)), fun i α => by rw [← mapPowMapXEq, coeff_map]; exact Subtype.prop _,
      C (w ^ (1 * q.totalDegree)) * bind₁ (EncPrimrecCondition.natDegreeNeEval g⁻¹).F (map (algebraMap K L) s), MvPolynomial.funext fun y => by
        obtain ⟨y, rfl⟩ := mulVec_surjective_iff_isUnit.2 g.isUnit y
        rw [EncPrimrecCondition.evalIdentity_56, EncPrimrecCondition.arithmeticActionIdentity_35, hw, mvPolynomialIdentity_13 u, ev, natDegreeBound _ _ _ q3Impl,
          map_mul, map_mul, ev, ev, eval_C, mul_left_comm]⟩)
    obtain ⟨G, hG⟩ : ∃ G, map k₀.subtype G = r • bind₁ (EncPrimrecCondition.natDegreeNeEval g⁻¹).F (map (algebraMap K L) q) :=
      mem_range_map_iff_coeffs_subset.2 fun x b => (mem_coeffs_iff.1 b).elim fun α e => ⟨⟨_, hr α⟩, e.2.symm⟩
    refine ⟨_, (pre (fun y => aeval y q = 0) ⟨G, (SubfieldWittVectorCondition.totalDegreeEqM (IsHomogeneous.of_map k₀.subtype.injective
      (hG ▸ (homogeneousSubmodule _ L _).smul_mem r u)) fun z => smul_ne_zero tendstoGtAtTop v.ne_zero (by rw [← hG, z, map_zero])).1,
      fun y => by rw [hG, smul_eval, ev, mul_eq_zero, or_iff_right tendstoGtAtTop]⟩ (m + l)).instLogDetMax_2 p1,
      fun y => Or.imp ?_ (p2 y), fun y z => ?_⟩
    · rintro ⟨_ | i, b, z⟩
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 analyticAtInProof
        exact ⟨l, by omega, (natDegreeBound _ _ _ q3Impl y).trans (mul_eq_zero_of_left z _)⟩
      · exact ⟨i, by omega, z⟩
    · exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans z)).imp
        (fun z => ⟨m, by omega, (natDegreeBound _ _ _ q4Impl y).trans (mul_eq_zero_of_left z _)⟩) (p3Impl y)

end ProjectiveDynamics.T
