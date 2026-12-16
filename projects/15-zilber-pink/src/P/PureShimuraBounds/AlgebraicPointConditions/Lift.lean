import P.MixedShimuraVarieties.CutOutByForms.EvalRenameModel
import P.PureShimuraBounds.AlgebraicPointConditions.AevalNeEval
import P.PureShimuraBounds.AlgebraicPointConditions.MatroidNofun
import P.PureShimuraBounds.ZariskiClosureBounds.MatrixEqSpan
set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace MixedShimuraBounds.subringInProof_2
open MvPolynomial PureShimuraBounds PureShimuraBounds.K PureShimuraBounds.U.polynomialInProof_3 Set
open SiegelOptimalBounds (MvPolynomialEvalCondition_5 SubfieldWittVectorCondition Le)
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity)
open SiegelModularVarieties.IntegralClosureBounds (submoduleInProof_10)
open MixedSiegelBounds (MatrixAttributeFromColsData ZModTailDistSigData NumberFieldFinrankCondition_4 MvPolynomialUnivCondition)
open PureShimura.mvPolynomialInProof_2 (mvPolynomialIdentity_11)
variable {B B' κ κ' : Type} {X V W : Set B} {θ : B → κ → ℂ} {θ' : B → κ' → ℂ} {R : ℕ}
theorem residueIffSub {a x : κ → ℂ} {b y : κ' → ℂ} (h : IdealIndRenameBindData (fun k : κ × κ' => a k.1 * b k.2) fun k => x k.1 * y k.2)
    (n : (fun k : κ × κ' => a k.1 * b k.2) ≠ 0) : IdealIndRenameBindData a x ∧ IdealIndRenameBindData b y := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨k, n⟩ := Function.ne_iff.1 n
  obtain ⟨n1, n2Impl⟩ := mul_ne_zero_iff.1 ((congrFun e k).trans_ne (mul_ne_zero s0 n))
  exact ⟨⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n)) n2Impl, funext fun i =>
    (eq_div_of_mul_eq n2Impl (congrFun e (i, k.2))).trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring)⟩,
    _, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n)) n1, funext fun i =>
      (eq_div_of_mul_eq n1 ((mul_comm _ _).trans (congrFun e (k.1, i)))).trans (by simp only [Pi.smul_apply, smul_eq_mul]; ring)⟩
variable [Fintype κ] [Fintype κ']
theorem lift (ζ : ℂ) {N d k : ℕ} {f : MvPolynomial κ ℂ} (h : f.totalDegree ≤ d) (w : f.IsHomogeneous k) (n : (κ →₀ ℕ) → ℕ → ℤ) (c : ℂ)
    (b : ∀ m i, |n m i| ≤ N) (e : ∀ m, c * f.coeff m = ∑ i ∈ Finset.range (d + 1), n m i * ζ ^ i) :
    ∃ F : MvPolynomial (Fin 1 ⊕ κ) ℤ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k ∧
      submoduleInProof_10 F (d + d) (f.support.card * ((d + 1) * N) : ℕ) ∧ ∀ w, aeval (Sum.elim (fun _ => ζ) w) F = c * eval w f := by
  refine ⟨∑ m ∈ f.support, ∑ i ∈ Finset.range (d + 1), C (n m i) * (MvPolynomial.X (.inl 0) ^ i * ∏ k ∈ m.support, MvPolynomial.X (.inr k) ^ m k),
    .sum _ _ _ fun m u => .sum _ _ _ fun i _ => ?_, fun t ρ r1 r2 => ?_, fun w => ?_⟩
  · convert (isWeightedHomogeneous_C _ _).mul (((isWeightedHomogeneous_X ℤ _ _).pow i).mul
      (IsWeightedHomogeneous.prod m.support (fun k => MvPolynomial.X (Sum.inr k : Fin 1 ⊕ κ) ^ m k) (fun k => m k • 1)
        (w := Sum.elim (fun _ => 0) fun _ => 1) fun k _ => (isWeightedHomogeneous_X ℤ _ (Sum.inr k)).pow (m k)))
    rw [← w (mem_support_iff.1 u)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ ((d + 1) * N * ρ ^ (d + d)) fun m u => ((norm_sum_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ (N * ρ ^ (d + d)) fun i v => ?_)).trans (by simp [mul_assoc]))).trans (by simp [mul_assoc])
    have a : ‖∏ k ∈ m.support, t (.inr k) ^ m k‖ ≤ ρ ^ d := by
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (g := fun k => ρ ^ m k) (fun _ _ => norm_nonneg _) fun k _ => (norm_pow _ _).trans_le
        (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ r1 ((le_totalDegree u).trans h)
    have a' : ‖t (.inl 0) ^ i‖ ≤ ρ ^ d := ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _)).trans
      (pow_le_pow_right₀ r1 (Nat.le_of_lt_succ (Finset.mem_range.1 v)))
    rw [norm_mul, norm_mul, pow_add, Complex.norm_intCast]
    exact mul_le_mul (by exact_mod_cast b m i) (mul_le_mul a' a (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  · simp only [map_sum, map_mul, map_pow, map_prod, aeval_X, eq_intCast, map_intCast, Sum.elim_inl, Sum.elim_inr]
    rw [eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
attribute [local irreducible] PureShimuraBounds.A
theorem aevalIffEval_4 (denIsIntegral : IsIntegralFactorialCondition) (detIdentity_2 : ContainsSpecialLinearNcardCondition) (b : ContainsSpecialLinearImpl R) (c : Fintype.card κ ≤ R) : ∃ ζ : ℂ, NumberFieldFinrankCondition_4 (fun _ : Fin 1 => ζ) (A 1 R) (A 1 R) ∧
    ∀ (f : MvPolynomial κ ℂ) k, matrixInProof_9 R f → f.IsHomogeneous k → ∃ F : MvPolynomial (Fin 1 ⊕ κ) ℤ, MatrixAttributeFromColsData (A 1 (A 1 R)) {F} ∧
      ∀ w, aeval (Sum.elim (fun _ => ζ) w) F = 0 ↔ eval w f = 0 := by
  obtain ⟨-, -, ζ, z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts, connInProof⟩ := detIdentity_2 R {z | IsAlgebraicSubringCondition R z} b fun _ h => h
  have l2Impl := AckLeAckLtAckRightTheory.rBound_3 1 R
  have Bd : ContainsSpecialLinearImpl (A 1 R) := b.trans l2Impl
  generalize A 1 R = d at *
  have l1 := le_refl d
  refine ⟨ζ, ?_, fun g k ⟨g2, continuousLinearMapInProof⟩ w => ?_⟩
  · rw [← powMemAddSubmonoid] at connInProof
    have : NumberField (IntermediateField.adjoin ℚ {ζ}) :=
      { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional z2Impl.tower_top }
    refine ⟨_, this, fun _ => ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩, connInProof.1.trans l1, fun _ => rfl, ?_⟩
    have h := PureShimura.SpecialClosureComplexity.expAevalIdentity.heightLogHeight (H := d + 1) (algebraMap (IntermediateField.adjoin ℚ {ζ}) ℂ)
      (x := (⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩ : IntermediateField.adjoin ℚ {ζ})) one_ne_zero (by
        rw [map_one, one_mul]
        rintro _ (rfl | rfl)
        · exact ⟨isIntegral_one, fun s => by rw [map_one, norm_one]; exact le_add_of_nonneg_left d.cast_nonneg⟩
        · exact ⟨z2Impl, fun s => (denIsIntegral _ _ ((denIsIntegral _ _ z1Impl).2.2.2.1 s)).1⟩)
    have h' := Real.log_le_log (Height.mulHeight₁_pos _) h
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d + 1 by positivity)
    rw [Real.log_pow] at h'
    rw [OptimalSubvarieties.ThetaGaloisOrbits.ht, Fintype.sum_unique, div_le_iff₀' (Nat.cast_pos.2 Module.finrank_pos)]
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_le (α := ℝ)).2 l1]) (Nat.cast_nonneg _))
  choose q q1Impl q2Impl q3Impl using fun m => finCasesExacts _ (continuousLinearMapInProof m)
  choose n k1Impl k2Impl using fun m i => ToFiniteDimensionalCoeffRenameNeTheory.totalDegreeEqAeval denIsIntegral (q2Impl m i)
  obtain ⟨F, pairIdentity, f1, f2⟩ := lift ζ (g2.trans l2Impl) w n d.factorial k1Impl fun m => by
    rw [← q3Impl, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (q1Impl m)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [k2Impl, Rat.smul_def, mul_assoc]
  have D : ∀ {j}, Le j d d := Le.subInProof_2 le_rfl
  refine ⟨F, forall_eq.2 ⟨fun t ρ r1 r2 => (f1 t ρ r1 r2).trans (mul_le_mul (by
    exact_mod_cast (ToFiniteDimensionalCoeffRenameNeTheory.rBound_3 Bd (Le.mul (Le.lamInProof_2 (AckLeAckLtAckRightTheory.cardBound_8 (c.trans l2Impl) (g2.trans l2Impl))
      (Le.pow (Le.add D Le.ackBound) (Le.add D Le.ackBound))) (Le.mul (Le.add D Le.ackBound) (Le.mul (Le.primrecGtFactorial D) D)))).trans
      Nat.lt_two_pow_self.le) (pow_le_pow_right₀ r1 (ToFiniteDimensionalCoeffRenameNeTheory.rBound_3 Bd (Le.add D D))) (by positivity) (by positivity)), k, pairIdentity⟩, fun w => ?_⟩
  rw [f2, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 d.factorial_ne_zero)]
theorem matrixEqEval_2 (p1 : SiegelModularVarieties.IntegralClosureBounds.colIdentityMemValuationSubring) {r : ℕ} {𝒢 : Set (MvPolynomial (Fin 0 ⊕ κ) ℤ)} (h : MatrixAttributeFromColsData r 𝒢) (l : 2 ^ r ≤ R) :
    ∃ T : Set (MvPolynomial κ ℂ), (∀ P ∈ T, matrixInProof_9 R P ∧ ∃ k, P.IsHomogeneous k) ∧ ZModTailDistSigData X θ 𝒢 0 = {p ∈ X | ∀ P ∈ T, eval (θ p) P = 0} := by
  refine ⟨(fun F => rename (Sum.elim Fin.elim0 id) (map (algebraMap ℤ ℂ) F)) '' 𝒢, forall_mem_image.2 fun F m => ⟨AckLeAckLtAckRightTheory.submoduleRename (by
    rintro (i | i) (i' | i') e; exacts [i.elim0, i.elim0, i'.elim0, congrArg _ e]) ⟨((Finset.sup_mono (support_map_subset _ F)).trans
      (p1 _ F _ _ (h F m).1).1).trans (Nat.lt_two_pow_self.le.trans l), fun μ => ?_⟩, (h F m).2.imp fun k i => ?_⟩,
    Set.ext fun p => and_congr_right' ((forall₂_congr fun F _ => ?_).trans forall_mem_image.symm)⟩
  · rw [coeff_map]
    exact AckLeAckLtAckRightTheory.subringInProof_14 (by exact_mod_cast ((p1 _ F _ _ (h F m).1).2 μ).trans (show (2 : ℝ) ^ r ≤ R by exact_mod_cast l)) (Nat.one_le_two_pow.trans l)
  · rw [show (Sum.elim (fun _ => 0) fun _ => 1 : Fin 0 ⊕ κ → ℕ) = 1 from funext (Sum.rec (·.elim0) fun _ => rfl)] at i
    exact ((show F.IsHomogeneous k from i).map _).rename_isHomogeneous
  · rw [eval_rename, eval_map, aeval_def, show θ p ∘ Sum.elim Fin.elim0 id = Sum.elim (0 : Fin 0 → ℂ) (θ p) from funext (Sum.rec (·.elim0) fun _ => rfl)]

variable (coeffEqSign : SubringAddSubmonoidCondition) (b : ContainsSpecialLinearImpl R) (c : Fintype.card κ ≤ R) (c' : Fintype.card κ' ≤ R)
include coeffEqSign b c c'
theorem self (ε : κ' ≃ κ) (e : ∀ p i, θ' p i = θ p (ε i)) (g : ElimCardValuationSubringCondition R fun x => ∃ p ∈ X, IdealIndRenameBindData (θ' p) x) : ElimCardValuationSubringCondition (A 9 R) (MatrixCardCondition X θ θ) := by
  have := SubringEqvCondition.sAImpl coeffEqSign b
  have : mulIdentity (sAImpl b) (Fintype.card κ) 0 := ⟨c⟩
  have : mulIdentity (sAImpl b) (Fintype.card κ') 0 := ⟨c'⟩
  generalize hS : (fun x => ∃ p ∈ X, IdealIndRenameBindData (θ' p) x) = S at g
  have := (logDet.subringLinearMap (s := sAImpl b) g).comp
  have k : ElimCardValuationSubringCondition ((sAImpl b).mvPolynomialInProof_3 9) fun p : (κ → ℂ) × (κ → ℂ) => S (fun i => p.1 (ε i)) ∧ ∃ t : ℂ, ¬t = 0 ∧ ∀ i, p.2 i = t * p.1 i := aMembership_2 (sAImpl b) 9
  subst hS
  unfold A
  refine (congrArg (ElimCardValuationSubringCondition _) (funext fun p => propext ⟨?_, fun ⟨⟨y, u, s, s0, o⟩, t, t0, o'⟩ => ?_⟩)).mpr k
  · rintro ⟨y, u, s, t, s0, t0, rfl⟩
    exact ⟨⟨y, u, s, s0, funext fun i => congrArg (s * ·) (e y i).symm⟩, t / s, div_ne_zero t0 s0, fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp⟩
  · have : p.1 = s • θ y := funext fun i => by simpa [e] using congrFun o (ε.symm i)
    exact ⟨y, u, s, t * s, s0, mul_ne_zero t0 s0, Prod.ext this (funext fun i => by rw [o', this]; exact (mul_assoc _ _ _).symm)⟩
variable (colLeSpan : ContainsSpecialLinearCardCondition) (g : ElimCardValuationSubringCondition R (MatrixCardCondition X θ θ'))
include colLeSpan g
theorem isAlgebraicInProof_9 (v : MvPolynomialEvalCondition_5 X θ univ R V) (l : V ⊆ W) (h : ∀ q ∈ W, ∃ p ∈ V, IdealIndRenameBindData (θ' p) (θ' q)) {w ω : ℕ} (d : MvPolynomialUnivCondition θ' w ω W) :
    MvPolynomialUnivCondition θ' w (A 27 (A 9 R)) W := fun a => by
  have dimInProof_3 := AckLeAckLtAckRightTheory.rBound_3 9 R
  by_cases z : Fintype.card κ' < Fintype.card (Fin (w + 2))
  · obtain ⟨i, i', n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt a z
    exact ⟨.X i - .X i', sub_ne_zero.2 (X_injective.ne n), ⟨⟨1, (P.starIdentity b (k := 1)).trans (dimInProof_3.trans (AckLeAckLtAckRightTheory.rBound_3 27 _)), IsHomogeneous.sub
      (isHomogeneous_X ℂ i) (isHomogeneous_X ℂ i')⟩, fun _ => trivial⟩, fun p _ => by simp [e]⟩
  replace z := (not_lt.1 z).trans c'
  have k : ElimCardValuationSubringCondition (A 9 R) fun p : (κ → ℂ) × (Fin (w + 2) → ℂ) => ∃ u : κ' → ℂ, MatrixCardCondition X θ θ' (p.1, u) ∧ ∀ i, p.2 i = u (a i) := by
    have := SubringEqvCondition.sAImpl coeffEqSign b
    have : mulIdentity (sAImpl b) (Fintype.card κ) 0 := ⟨c⟩
    have : mulIdentity (sAImpl b) (Fintype.card κ') 0 := ⟨c'⟩
    have : mulIdentity (sAImpl b) (Fintype.card (Fin (w + 2))) 0 := ⟨z⟩
    have := (logDet.subringLinearMap (s := sAImpl b) g).comp
    unfold A
    exact aMembership_2 (sAImpl b) 9
  have g' : ElimCardValuationSubringCondition (A 9 R) (MatrixCardCondition X θ fun p => θ' p ∘ a) := by
    refine (congrArg (ElimCardValuationSubringCondition _) (funext fun p => propext ⟨?_, fun ⟨u, ⟨y, m, s, t, s0, t0, o⟩, o'⟩ => ⟨y, m, s, t, s0, t0,
      Prod.ext (congrArg Prod.fst o :) (funext fun i => (o' i).trans (congrFun (congrArg Prod.snd o :) _))⟩⟩)).mpr k
    rintro ⟨y, m, s, t, s0, t0, rfl⟩
    exact ⟨_, ⟨y, m, s, t, s0, t0, rfl⟩, fun _ => rfl⟩
  obtain ⟨f, pairIdentity, ⟨⟨k, -, f1⟩, -⟩, f2⟩ := d a
  obtain ⟨x, n⟩ := U.valueNeZero_13 pairIdentity
  have := mt (fun h => evalEqZero_78 (x := x) (b.trans dimInProof_3) (c.trans dimInProof_3) (z.trans dimInProof_3) colLeSpan coeffEqSign g' (v.imp fun _ u => ⟨fun P m => admValuationBound (u.1 P m) dimInProof_3, u.2⟩) h f1
    fun y m => f2 y (l m)) n
  simp only [not_forall] at this
  obtain ⟨P, p1, p2, p3Impl⟩ := this
  refine ⟨P, fun e => p3Impl (by rw [e, map_zero]), p1, fun q m => ?_⟩
  obtain ⟨p, m', s, -, e⟩ := h q m
  obtain ⟨k, -, o⟩ := p1.1
  rw [e, show (s • θ' p) ∘ a = s • (θ' p ∘ a) from rfl, mvPolynomialIdentity_11 o, p2 p m', mul_zero]
theorem indexDistinct_3 (denIsIntegral : IsIntegralFactorialCondition) (detIdentity_2 : ContainsSpecialLinearNcardCondition) {T : Set (MvPolynomial κ ℂ)} (t : ∀ P ∈ T, matrixInProof_9 R P ∧ ∃ k, P.IsHomogeneous k) {X' V' : Set B'} {Θ : B' → κ' → ℂ}
    (cl : SiegelModularVarieties.F.ClosedImpl X' (isHomogeneousIdentity Θ) V') (h : ∀ w ∈ V', ∃ p ∈ {p ∈ X | ∀ P ∈ T, eval (θ p) P = 0}, IdealIndRenameBindData (θ' p) (Θ w))
    (h' : ∀ p ∈ {p ∈ X | ∀ P ∈ T, eval (θ p) P = 0}, ∃ w ∈ V', θ' p = Θ w) : ∃ (𝒢 : Set (MvPolynomial (Fin 1 ⊕ κ') ℤ)) (a : Fin 1 → ℂ),
      MatrixAttributeFromColsData (A 20 R) 𝒢 ∧ NumberFieldFinrankCondition_4 a (A 19 R) (A 19 R) ∧ V' = ZModTailDistSigData X' Θ 𝒢 a := by
  have d : ElimCardValuationSubringCondition R fun u : κ → ℂ => ∀ P ∈ T, eval u P = 0 := fun _ u _ u' e z P m => by
    have k : ∀ u : κ → ℂ, ev u (rename (·, ()) P) = eval u P := fun u => eval_rename _ _ _
    exact (k u').symm.trans (((e _ _ (AckLeAckLtAckRightTheory.submoduleRename (Prod.mk_left_injective ()) (t P m).1) (AckLeAckLtAckRightTheory.matrixMvPolynomial_4 (AckLeAckLtAckRightTheory.subringCard (PureShimuraBounds.K.P.starIdentity b)))).1
      ((k u).trans ((z P m).trans (eval_C _).symm))).trans (eval_C _))
  have k : ElimCardValuationSubringCondition (A 9 R) fun p : Unit × (κ' → ℂ) => ∃ u : κ → ℂ, MatrixCardCondition X θ θ' (u, p.2) ∧ (fun u => ∀ P ∈ T, eval u P = 0) u := by
    have := SubringEqvCondition.sAImpl coeffEqSign b
    have : mulIdentity (sAImpl b) (Fintype.card κ) 0 := ⟨c⟩
    have : mulIdentity (sAImpl b) (Fintype.card κ') 0 := ⟨c'⟩
    generalize (fun u : κ → ℂ => ∀ P ∈ T, eval u P = 0) = S at d
    have := (logDet.subringLinearMap (s := sAImpl b) g).comp
    have := (logDet.subringLinearMap (s := sAImpl b) d).comp
    unfold A
    exact aMembership_2 (sAImpl b) 9
  have id := ((colLeSpan Unit _ _ _ () (b.trans (AckLeAckLtAckRightTheory.rBound_3 9 R)) (Nat.zero_le _) (c'.trans (AckLeAckLtAckRightTheory.rBound_3 9 R)) k).2 _ (Or.inl rfl)).2 (·.elim)
  rw [AckLeAckLtAckRightTheory.addIdentity_4] at id
  obtain ⟨ζ, z1Impl, z2Impl⟩ := aevalIffEval_4 denIsIntegral detIdentity_2 (b.trans (AckLeAckLtAckRightTheory.rBound_3 (9 + 9) R)) (c'.trans (AckLeAckLtAckRightTheory.rBound_3 _ R))
  simp only [AckLeAckLtAckRightTheory.addIdentity_4] at z1Impl z2Impl
  obtain ⟨U, u, e⟩ := cl
  refine ⟨{F | MatrixAttributeFromColsData (A 20 R) {F} ∧ ∀ w ∈ V', aeval (Sum.elim (fun _ => ζ) (Θ w)) F = 0}, _, fun F m => m.1 F rfl, z1Impl, Subset.antisymm
    (fun w m => ⟨(e.le m).1, fun F n => n.2 w m⟩) fun w m => e.ge ⟨m.1, fun f n => ?_⟩⟩
  obtain ⟨i, P, p, -, rfl⟩ := u n
  refine (id.le.trans (Ideal.span_le.2 ?_) : _ ≤ RingHom.ker (eval (Θ w))) ?_
  · rintro f ⟨f1, f2, f3Impl⟩
    refine (sum_homogeneousComponent f).subst (motive := (· ∈ RingHom.ker (eval (Θ w)))) (sum_mem fun i l => ?_)
    obtain ⟨F, a1, a2⟩ := z2Impl _ i ⟨(homogeneousComponent_isHomogeneous i f).totalDegree_le.trans ((Finset.mem_range_succ_iff.1 l).trans f2), fun μ => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [f3Impl μ, AckLeAckLtAckRightTheory.subringCard (AckLeAckLtAckRightTheory.oneLeR (f3Impl μ))]⟩ (homogeneousComponent_isHomogeneous i f)
    refine (a2 _).1 (m.2 F ⟨a1, fun y v => (a2 _).2 (aevalEqZero_11 (fun s s0 => ?_) (Finset.mem_range.1 l))⟩)
    obtain ⟨p, q, s', s1, o⟩ := h y v
    exact f1 _ ⟨_, ⟨p, q.1, 1, s * s', one_ne_zero, mul_ne_zero s0 s1, Prod.ext (one_smul _ _).symm (by rw [o, smul_smul])⟩, q.2⟩
  · rintro x ⟨v, ⟨y, m, s, s', s0, -, o⟩, z⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj o
    obtain ⟨w', w1Impl, w2Impl⟩ := h' y ⟨m, fun P n => (t P n).2.elim fun k q =>
      (mul_eq_zero.1 ((mvPolynomialIdentity_11 q _ _).symm.trans (z P n))).resolve_left (pow_ne_zero _ s0)⟩
    exact (mvPolynomialIdentity_11 p _ _).trans (mul_eq_zero_of_right _ (w2Impl ▸ (e.le w1Impl).2 _ n))
end MixedShimuraBounds.subringInProof_2
