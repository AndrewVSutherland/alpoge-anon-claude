import P.SpecialClosureComplexity.HilbertFunctionBounds.SubgroupZModPolynomialIdentity
import P.SpecialClosureComplexity.HilbertFunctionBounds.FinSuccEquivRepeat

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory
open Matrix PureShimura.L Filter Topology
open MvPolynomial hiding funext
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2)
open W (aevalIff_2 PowLePowRightOneLeTwoCondition CardCondition)
open GaloisActionOnPoints.CosAddSinAddTheory (subsemiringDepIffMvPolynomial)
theorem primeBound {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (hz : W.RangeFinrankCondition) (e r w w' : ℕ) (tendstoGtCoeff : PureShimuraBounds.NumberFieldFullCondition.subgroupZMod_53 e (e.factorial + 3 * e + 4)) (_ : r ≤ PureShimuraBounds.A 1 submoduleInProof_30)
    (_ : w ≤ PureShimuraBounds.A 1 submoduleInProof_30) (_ : w' ≤ submoduleInProof_30) : ∃ c : ℕ, (e ≤ submoduleInProof_30 → c ≤ PureShimuraBounds.A 30 submoduleInProof_30) ∧ ∀ (A κ : Type) [Fintype κ] (𝓕 : ℕ → Set (A → ℂ)) (Z Ξ : Set A)
    (π : A → Fin (e + 1) → ℂ) (s : A → ℂ) (z u : A → κ → ℂ) (q : Fin (e + 1) → MvPolynomial κ ℤ) (T b : ℕ), Fintype.card κ = r → submoduleCompletion 𝓕 →
    MvPolynomialIsHomogeneousCondition_14 𝓕 Z → matrixInProof_16 𝓕 Z e T → 0 < w' → (∀ i, (π · i) ∈ 𝓕 w') → s ∈ 𝓕 w → (∀ i, (z · i) ∈ 𝓕 w) → (∀ y, s y ≠ 0 → ∀ i, z y i = s y * u y i) →
    (∀ i, (q i).totalDegree ≤ T ∧ ∀ m, |(q i).coeff m| ≤ T) → MvPolynomialIsHomogeneousCondition_19 Z π → Ξ ⊆ Z → (∀ j ≤ (T + 2) ^ c, ∀ Φ : MvPolynomial _ ℂ,
      Φ.IsHomogeneous j → (∀ y ∈ Ξ, eval (π y) Φ = 0) → Φ = 0) →
    (∀ y ∈ Ξ, s y ≠ 0 → ∃ t : ℂ, t ≠ 0 ∧ PowLePowRightOneLeTwoCondition b t ∧ ∀ i, PowLePowRightOneLeTwoCondition b (t * u y i)) → ∃ P : MvPolynomial (Fin (e + 1)) ℂ, P ≠ 0 ∧
      P.totalDegree ≤ (T + 2) ^ c ∧ (∀ m, PowLePowRightOneLeTwoCondition ((T + b + 2) ^ c : ℕ) (P.coeff m)) ∧ ∀ y ∈ Z, s y ≠ 0 → eval (fun i => aeval (u y) (q i)) P = 0 := by
  obtain ⟨c1, l1, tendstoGtCoeff⟩ : ∃ c, (e ≤ submoduleInProof_30 → c ≤ PureShimuraBounds.A 3 submoduleInProof_30) ∧ PureShimuraBounds.NumberFieldFullCondition.subgroupZMod_53 e c := ⟨_, fun _ => by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, tendstoGtCoeff⟩
  obtain ⟨K, hK, isRegularInProof⟩ : ∃ K : ℕ → ℕ, (∀ T, K T = T * (w + (e + 1) * (w * T) + 1) ^ e) ∧ HFCondition K := ⟨_, fun _ => rfl, by
    repeat' first | exact .idImpl | exact .coeffEqSupport _ | apply HFCondition.add | apply HFCondition.mul | apply HFCondition.pow⟩
  obtain ⟨c, cl, hc⟩ := PureShimuraBounds.ValInvImpTheory.powBoundInProof_273 (f := fun T => (w' + (w + (e + 1) * (w * T * K T)) + T + 2) ^ c1 + (e + 1) * K T +
    (K T + 1) ^ (e + 1) * ((e + 1) * (K T * ((T + 1) ^ r * T + T * T)) + (K T + 1) ^ (e + 1)))
    (by repeat' first | exact isRegularInProof | exact .idImpl | exact .coeffEqSupport _ | apply HFCondition.add | apply HFCondition.mul | apply HFCondition.pow)
  replace hc := fun T : ℕ => Nat.cast_le.1 ((hc T T T.cast_nonneg (le_add_of_nonneg_right zero_le_one)).trans_eq
    (by norm_cast : _ = (((T + 2) ^ c : ℕ) : ℝ)))
  refine ⟨c, fun l => cl.trans (by
    have := l1 l
    have : K 2 ≤ PureShimuraBounds.A 9 submoduleInProof_30 := by rw [hK]; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
    beta_reduce; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity), fun A κ _ 𝓕 Z Ξ π s z u q T b cr G ir dg powerSeries p1 p2 p3Impl primrecGtPair primrecGt ind sub inlGt smImpl => ?_⟩
  clear cl l1
  subst cr
  have hk := hK T
  have km : K T ≤ K (T + b) := by rw [hK, hK]; have := Nat.le_add_right T b; gcongr
  have h1 := hc T
  have h2 := le_add_self.trans (hc (T + b))
  generalize K T = k at hk km h1
  let R := fun (μ : Fin (e + 1) → Fin (k + 1)) (s : ℂ) (z : κ → ℂ) => ∏ i, aevalIdentity_45 T (q i) s z ^ (μ i : ℕ) * (s ^ T) ^ (k - μ i)
  have r1 : ∀ (v : _ → ℂ) s (z u : κ → ℂ), s ≠ 0 → (∀ i, z i = s * u i) →
      (∑ μ, v μ * R μ s z = 0 ↔ ∑ μ, v μ * ∏ i, aeval u (q i) ^ (μ i : ℕ) = 0) := fun v s z u s0 a => by
    have : ∀ μ, R μ s z = (∏ _ : Fin (e + 1), (s ^ T) ^ k) * ∏ i, aeval u (q i) ^ (μ i : ℕ) := fun μ => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [aevalIdentityEqAeval_2 (primrecGt i).1 s a, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (μ i).is_le]
    simp only [this, mul_left_comm (v _), ← Finset.mul_sum]
    exact mul_eq_zero_iff_left (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (pow_ne_zero _ s0))
  have r2 : ∀ μ, (fun y => s y * R μ (s y) (z y)) ∈ 𝓕 (w + (e + 1) * (w * T * k)) := fun μ =>
    BallDifferentiableOnCondition.mul G p2 (BallDifferentiableOnCondition.inlMemInr G Finset.univ (w := fun _ => w * T * k) fun i _ => BallDifferentiableOnCondition.mul G (BallDifferentiableOnCondition.finrankEqSubmodule G (aevalIdentityMemMul_2 (primrecGt i).1 G p2 p3Impl) _)
      (BallDifferentiableOnCondition.finrankEqSubmodule G (BallDifferentiableOnCondition.finrankEqSubmodule G p2 T) _) (by rw [← mul_add, Nat.add_sub_cancel' (μ i).is_le])) (by simp)
  have addBound : ∀ (v : _ → ℂ) y, ∑ μ, v μ * (s y * R μ (s y) (z y)) = 0 ↔ (s y ≠ 0 → ∑ μ, v μ * ∏ i, aeval (u y) (q i) ^ (μ i : ℕ) = 0) :=
    fun v y => by
      simp only [mul_left_comm (v _), ← Finset.mul_sum, mul_eq_zero, or_iff_not_imp_left]
      exact forall_congr' fun n => r1 v _ _ _ n (primrecGtPair y n)
  obtain ⟨a, a0, a1⟩ := BallDifferentiableOnCondition.sumDistinct_2 (dg _) (fun (_ : Unit) μ => _) (fun _ => r2) (by
    rw [Fintype.card_unit, one_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ']
    refine ((Nat.mul_le_mul_left T (Nat.pow_le_pow_left (m := (w + (e + 1) * (w * T) + 1) * (k + 1)) (by
      nlinarith [Nat.zero_le (w * k), Nat.zero_le ((e + 1) * (w * T))]) e)).trans_eq (by rw [mul_pow, ← mul_assoc, ← hk])).trans_lt
        (Nat.mul_lt_mul_of_pos_right k.lt_succ_self (by positivity)))
  choose t t0 t1 t2 using fun y : {y ∈ Ξ | s y ≠ 0} => smImpl y y.2.1 y.2.2
  obtain ⟨μ, n⟩ := Function.ne_iff.1 a0
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := W.ConsInjectiveIffLinearIndependentTheory.comapEqValuation (hz _ _ (fun y μ => R μ (t y) fun i => t y * u y i) ((e + 1) * (k * ((T + 1) ^ Fintype.card κ *
    T + T * b)) : ℕ) ((k + 1) ^ (e + 1)) (Nat.cast_nonneg _) (fun y μ => W.ConsInjectiveIffLinearIndependentTheory.mono (W.ConsInjectiveIffLinearIndependentTheory.inlMemInr _ _ _ fun i _ => W.ConsInjectiveIffLinearIndependentTheory.mul
      (W.ConsInjectiveIffLinearIndependentTheory.pow (cardAevalIdentity (primrecGt i).1 (primrecGt i).2 (t1 y) (t2 y)) _) (W.ConsInjectiveIffLinearIndependentTheory.pow (W.ConsInjectiveIffLinearIndependentTheory.mono (W.ConsInjectiveIffLinearIndependentTheory.pow (t1 y) T) (le_add_of_nonneg_left
        (Nat.cast_nonneg ((T + 1) ^ Fintype.card κ * T)))) _)) (by
      simp only [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' (μ _).is_le]
      simp)) ((Submodule.finrank_le _).trans_eq (by simp)) a fun y => (dotProduct_comm _ _).trans
        ((r1 a _ _ _ (t0 y) fun _ => rfl).2 ((addBound a y).1 (a1 () y (sub y.2.1)) y.2.2))) n
  obtain ⟨P, b1Impl, b2Impl, b3Impl, b4Impl⟩ := mk (Function.ne_iff.2 ⟨μ, v0⟩)
  refine ⟨P, b1Impl, b2Impl.trans (le_trans (by omega) h1), fun m => (b3Impl m).elim (fun e => e ▸ W.ConsInjectiveIffLinearIndependentTheory.aevalIff) fun ⟨ν, e⟩ => e ▸ W.ConsInjectiveIffLinearIndependentTheory.mono (v2 ν)
    (by
      refine le_trans ?_ (Nat.cast_le.2 h2)
      have := Nat.le_add_right T b
      have := Nat.le_add_left b T
      norm_cast
      gcongr), fun y m => (b4Impl _).symm ▸ (addBound v y).1 (by_contra fun n => ?_)⟩
  obtain ⟨j, Φ, c1, c2, c3Impl, ofNatCond⟩ := tendstoGtCoeff A 𝓕 Z π _ w' _ T G ir dg powerSeries p1 ind (BallDifferentiableOnCondition.gramEqDet G Finset.univ v fun μ _ => r2 μ) ⟨y, m, n⟩
  exact c2 (inlGt j (c1.trans (le_trans (by omega) h1)) Φ c3Impl fun x o => ofNatCond x (sub o) ((addBound v x).2 fun n =>
    (r1 v _ _ _ (t0 ⟨x, o, n⟩) fun _ => rfl).1 ((dotProduct_comm _ _).trans (v1 ⟨x, o, n⟩))))
theorem existsExpCore (cn : AutomorphicForms.BasisAevalIdentityCondition) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (hz : W.RangeFinrankCondition) (isHomogeneousIdentity : SubmoduleCompletionBaseCondition) (S : EvenAevalIdentityValuationData) : PureShimuraBounds.NumberFieldFullCondition.PlaceGenusCondition S := by
  rintro fr D submoduleInProof_30 factorialBoundIdentity nlImpl ⟨_, w, wl, wt⟩ ⟨c2, _, oneLtValuation⟩ ⟨c3Impl, _, hk⟩
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨G, -, f3Impl⟩ := isHomogeneousIdentity D
  have finsuppStrictBound : 0 < w := wt.1
  have subringInProof_505 : ∀ i, ((S.C D).θ 3 · i) ∈ finiteDimensionalAdjoin D (D.subMembership 3) w := fun i => by
    have := (wt.2 1 ((S.C D).θ 3 · i)).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X i).symm⟩
    rwa [mul_one] at this
  choose cc cl hc using fun e => primeBound factorialBoundIdentity hz e (Fintype.card (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3))) (w + w) w (fr e).1
    (by rw [Fintype.card_sum, Fintype.card_fin]; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity) (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity) wl
  obtain ⟨C, _, hC⟩ := PureShimuraBounds.NumberFieldFullCondition.B.submoduleEqTop fun e l => cl e (le_trans l nlImpl)
  obtain ⟨c, analyticAtInProof, he⟩ := PureShimuraBounds.ValInvImpTheory.powBoundInProof_273 (f := fun T => (T + 2 * (T + (T + (T + (T + 2) ^ C + 2) ^ c2) + 2) ^ c3Impl + 2) ^ C)
    (by repeat' first | exact .idImpl | exact .coeffEqSupport _ | apply HFCondition.add | apply HFCondition.mul | apply HFCondition.pow)
  refine ⟨c, analyticAtInProof.trans (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity), fun y k η V δ B B' N d i₀ i₁ q ikImpl ho o de hm totalDegreeIffEval dl le hq => ?_⟩
  obtain ⟨I, oneLtValuation⟩ := oneLtValuation y k η V B' ikImpl ho o de
  replace hk := fun α N => hk y o.1 η α N ho.1 ⟨b.model.ne y o.1, ho.2.imp fun s a => ⟨a.1, fun i => (a.2 i).2⟩⟩
  have hValuePos_3 := ho.1
  obtain ⟨T, t1, t2, t3Impl⟩ := contDiffAtEqFderiv_2 (Module.finrank ℚ k) B hValuePos_3
  replace he := he T _ (by positivity) t2
  replace hC := hC _ (minpolyIdentityLeFinrank (U := V) (x := y))
  have iso := idealIsGeneral hm totalDegreeIffEval
  have aevalMemSubmodule := subsemiringDepIffMvPolynomial.1 iso
  have g1 : ∀ i, ((S.C D).θ 3 · i) ∈ finiteDimensionalAdjoin D (D.subMembership (3 * N ^ 2)) w := fun i =>
    ⟨(subringInProof_505 i).1, fun γ a => (subringInProof_505 i).2 γ (lo (dvd_mul_right _ _) a)⟩
  have g2 := fun i => f3Impl δ _ _ w _ iso (lo (one_dvd _)) (lo (one_dvd _)) (fun γ => valuationIdentity_10 cn lv iso totalDegreeIffEval) (subringInProof_505 i)
  generalize (S.C D).θ 3 = θ at oneLtValuation hk g1 g2 ⊢
  obtain ⟨P, p1, p2, p3Impl, primrecGtPair⟩ := hc _ _ _ (finiteDimensionalAdjoin D (D.subMembership (3 * N ^ 2))) (D.submoduleSubmodule V y) {x ∈ D.submoduleSubmodule V y | ∃ α N', D.Hom D α ∧ MvPolynomialIsHomogeneousCondition_2 N' α ∧
      Real.log N' ≤ ((T + (T + 2) ^ C + 2) ^ c2 : ℕ) ∧ x = aevalIff_2 α y} (fun x => θ x ∘ I) _
    (fun x => Sum.elim (fun i => θ x i * (θ (aevalIff_2 δ x) i₁ / D.castGt (InvariantKernel.matrixInProof_8 δ) x ^ w)) fun i => θ x i₀ * (θ (aevalIff_2 δ x) i / D.castGt (InvariantKernel.matrixInProof_8 δ) x ^ w))
    (fun x => Sum.elim (SiegelModularVarieties.F.totalDegreeEqAeval θ i₀ x) (SiegelModularVarieties.F.totalDegreeEqAeval θ i₁ (aevalIff_2 δ x))) q T (2 * (T + (T + (T + (T + 2) ^ C + 2) ^ c2) + 2) ^ c3Impl) rfl (G _)
    ⟨⟨y, o.1, (sub_self y).symm ▸ zero_mem _⟩, fun _ _ f a g a' => (addBound_3 D V y o).2.2.2.2.2.2.2.1 f g a.1.1 a'.1.1⟩
    (arithmeticInProof_99 dl dvd_rfl (by omega)) finsuppStrictBound (fun i => g1 _) (BallDifferentiableOnCondition.mul (G _) (g1 i₀) (g2 i₁) rfl)
    (Sum.forall.2 ⟨fun i => BallDifferentiableOnCondition.mul (G _) (g1 i) (g2 i₁) rfl, fun i => BallDifferentiableOnCondition.mul (G _) (g1 i₀) (g2 i) rfl⟩) (fun x n => by
      have n1 := left_ne_zero_of_mul n
      have n2Impl := (div_ne_zero_iff.1 (right_ne_zero_of_mul n)).1
      rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, SiegelModularVarieties.F.totalDegreeEqAeval] <;> field_simp)
    (fun i => ⟨(hq i).1.trans (by omega), fun m => ((hq i).2 m).trans (by omega)⟩)
    (fun j Φ a z => oneLtValuation j Φ a fun α _ _ _ _ m => z _ m) (Set.sep_subset _ _) (fun j l Φ a z => oneLtValuation j Φ a fun α N' u v s m =>
      z _ ⟨m, α, N', u, v, s.trans (by
        have : (B' : ℝ) ≤ B := Nat.cast_le.2 (by omega)
        have : (j : ℝ) ≤ _ := Nat.cast_le.2 (l.trans (hC T))
        rw [Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _), rfl⟩) (by
      rintro _ ⟨m, α, N', u, v, s, rfl⟩ n
      have n1 := left_ne_zero_of_mul n
      have n2Impl := (div_ne_zero_iff.1 (right_ne_zero_of_mul n)).1
      obtain ⟨-, s1, a0, a1⟩ := hk α N' u v
      obtain ⟨-, s2, b0Impl, b1Impl⟩ := hk (δ * α) (N * N') (subsemiringDepIffMvPolynomial.2 (mulIdentity_4 δ α ▸ AutomorphicForms.G.StarCastGtCondition.mul aevalMemSubmodule (subsemiringDepIffMvPolynomial.1 (idealIsGeneral u v)))).2.2 (by
        obtain ⟨x0, x1, A, B, a, b⟩ := totalDegreeIffEval
        obtain ⟨y0Impl, y1Impl, A', B', a', b'⟩ := v
        have z : ∀ A B : FlipCondition D.n ℤ, SubgroupZModCondition.isAlgebraicIff (A * B) = SubgroupZModCondition.isAlgebraicIff A * SubgroupZModCondition.isAlgebraicIff B := fun _ _ => Matrix.map_mul (f := Int.castRingHom ℚ)
        exact ⟨Nat.mul_pos x0 y0Impl, det_mul δ α ▸ mul_ne_zero x1 y1Impl, A * A', B' * B,
          by rw [z, a, a', smul_mul_smul_comm, Nat.cast_mul],
          by rw [z, b, b', smul_mul_smul_comm, Matrix.mul_inv_rev, Nat.cast_mul, mul_comm]⟩)
      rw [show aevalIff_2 (δ * α) y = aevalIff_2 δ (aevalIff_2 α y) from (congrArg (· *ᵥ y) (mulIdentity_4 δ α)).trans (mulVec_mulVec _ _ _).symm, Nat.cast_mul,
        Real.log_mul (Nat.cast_ne_zero.2 totalDegreeIffEval.1.ne') (Nat.cast_ne_zero.2 v.1.ne')] at b1Impl
      have k := fun i j => W.ConsInjectiveIffLinearIndependentTheory.mono (B' := (2 * (T + (T + (T + (T + 2) ^ C + 2) ^ c2) + 2) ^ c3Impl : ℕ)) (W.ConsInjectiveIffLinearIndependentTheory.mul (a1 i) (b1Impl j)) (by
        have := Real.log_natCast_nonneg N
        have := Real.log_natCast_nonneg N'
        have := (Real.log_le_self N.cast_nonneg).trans (Nat.cast_le.2 (by omega : N ≤ T))
        have : η ≤ T := le_trans (by linarith [(Module.finrank ℚ k).cast_nonneg (α := ℝ), B.cast_nonneg (α := ℝ)]) t1
        generalize (T + (T + 2) ^ C + 2) ^ c2 = Λ at s
        push_cast
        rw [two_mul]
        exact add_le_add (pow_le_pow_left₀ (by positivity) (by linarith) _) (pow_le_pow_left₀ (by positivity) (by linarith) _))
      refine ⟨_, mul_ne_zero (mul_ne_zero a0 n1) (mul_ne_zero b0Impl n2Impl), k i₀ i₁, Sum.forall.2 ⟨fun i => ?_, fun i => ?_⟩⟩
      · convert k i i₁ using 1
        simp only [Sum.elim_inl, SiegelModularVarieties.F.totalDegreeEqAeval]; field_simp
      · convert k i₀ i using 1
        simp only [Sum.elim_inr, SiegelModularVarieties.F.totalDegreeEqAeval]; field_simp)
  exact ⟨P, p1, (Nat.cast_le.2 (p2.trans ((hC T).trans (Nat.pow_le_pow_left (by omega) C)))).trans he,
    fun m => W.ConsInjectiveIffLinearIndependentTheory.mono (p3Impl m) ((Nat.cast_le.2 (hC _)).trans he), fun x m n n' => primrecGtPair x m (mul_ne_zero n (div_ne_zero n'
      (pow_ne_zero _ (matrixIdentity_276 δ ▸ (GaloisActionOnPoints.K.castGtDistinct cn aevalMemSubmodule m.1).1))))⟩
theorem existsSubmoduleCen {submoduleInProof_30 : ℕ} (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) {D : Dt} (totalDegreeEqElim : PureShimuraBounds.NumberFieldFullCondition.SizedSubringUnivDescPochhammerClass D submoduleInProof_30) : ∃ f, HFCondition f ∧ f 2 ≤ PureShimuraBounds.A 9 submoduleInProof_30 ∧
    ∀ U y (B T : ℕ), D.SubSubmoduleCondition U y → D.MatrixSubmoduleCondition U B → B ≤ T → ∃ N ≤ f T, D.MatrixSubmoduleCondition (D.cenImpl U) N := by
  have factorialBoundIdentity := totalDegreeEqElim.factorialBound
  have : submoduleInProof_30 ≤ submoduleInProof_30 := le_rfl
  obtain ⟨c, PP, re, -, leCiSupBddAboveRangeLe, -⟩ := PureShimuraBounds.NumberFieldFullCondition.B.polynomialIdentity totalDegreeEqElim.red
  obtain ⟨a, _, ha⟩ := totalDegreeEqElim.smImpl
  refine ⟨fun T => ((submoduleInProof_30 * T ^ 2 + 2) ^ a + 2) ^ a, by
    repeat' first | exact .idImpl | exact .coeffEqSupport _ | apply HFCondition.add | apply HFCondition.mul | apply HFCondition.pow, by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun U y B T o de le => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg hγ
  have o' := (TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction g o).1
  refine ((ha (D.cenImpl _) _ ((ha _ _ (AdelicGaloisAction.FiniteDimensionalMatrixCondition.mono (leCiSupBddAboveRangeLe P hP _ _ B hr o' (TorCondition.mulVecLinInProof g de)).1 (Nat.mul_le_mul le_rfl
    (Nat.pow_le_pow_left le 2)))).2 ⊥ (show (⊥ : CoeffConstantZeroCondition D.n) ≤ _ from bot_le)).2).1 _ (addBound_3 D _ _ o').2.2.2.1).imp fun N h => ⟨h.1, ?_⟩
  have := TorCondition.mulVecLinInProof (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg (inv_mem hγ)) h.2
  rwa [← aevalGtEval g, ← Submodule.map_comp, ← mulVecLin_mul, show algebraMapIffMul γ⁻¹ * algebraMapIffMul γ = 1 from (idealIdentityIdentity γ).2, mulVecLin_one,
    Submodule.map_id] at this
theorem submoduleFactorialBound_2 (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (etaleLam : CoprimeSubalgebraConditionCondition) (S : EvenAevalIdentityValuationData) : PureShimuraBounds.NumberFieldFullCondition.SubalgebraValuationPrimesCondition S := by
  classical
  rintro fr D submoduleInProof_30 totalDegreeEqElim ⟨_, -⟩ ⟨c1, _, dg⟩ ⟨ofNatCond, _, sl⟩ ⟨dvdRflAlg, _, aevalLeMul⟩
  have factorialBoundIdentity := totalDegreeEqElim.factorialBound
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨f, pf, _, supportEqUpdate⟩ := existsSubmoduleCen lv addBound_3 mulVecLinArithmeticAction totalDegreeEqElim
  obtain ⟨c2, _, el⟩ := totalDegreeEqElim.existsLeNatAbs
  obtain ⟨cc, cl, lo⟩ : ∃ cc : ℕ → ℕ, (∀ e ≤ submoduleInProof_30, cc e ≤ PureShimuraBounds.A 1 submoduleInProof_30) ∧ ∀ e, PureShimuraBounds.NumberFieldFullCondition.subgroupZMod_55 e (cc e) :=
    ⟨fun e => e + 4, fun e _ => by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun e => (fr e).2.2.1⟩
  obtain ⟨ofNatCond_2, _, hC⟩ := PureShimuraBounds.NumberFieldFullCondition.B.submoduleEqTop fun e l => cl e (le_trans l totalDegreeEqElim.sz.1)
  obtain ⟨dvdRflMk, _, hs⟩ : ∃ c ≤ PureShimuraBounds.A 1 submoduleInProof_30, PureShimuraBounds.NumberFieldFullCondition.subgroupZModSubmoduleCondition ((S.C D).r 3) c := ⟨_, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, (fr _).2.2.2.1⟩
  obtain ⟨β, hβ, pβ⟩ : ∃ β : ℕ → ℕ, (∀ T, β T = f T + (T + 2) ^ c2 + (T + 3 * ((T + 2) ^ c2) ^ 2 + 2) ^ c1 + 2) ∧ HFCondition β :=
    ⟨_, fun _ => rfl, by repeat' first | exact pf | exact .idImpl | exact .coeffEqSupport _ | apply HFCondition.add | apply HFCondition.mul | apply HFCondition.pow⟩
  have : β 2 ≤ PureShimuraBounds.A 15 submoduleInProof_30 := by rw [hβ]; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
  obtain ⟨c, analyticAtInProof, he⟩ := PureShimuraBounds.ValInvImpTheory.powBoundInProof_273 (f := fun T => (T + 2) ^ dvdRflAlg + 2 * ((T + 2) ^ dvdRflAlg + ((T + β T + 2) ^ ofNatCond + ((T + β T + 2) ^ ofNatCond + 2) ^ ofNatCond_2) + 2) ^ dvdRflMk)
    (by repeat' first | exact pβ | exact .idImpl | exact .coeffEqSupport _ | apply HFCondition.add | apply HFCondition.mul | apply HFCondition.pow)
  refine ⟨c, analyticAtInProof.trans (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity), fun y k η U t x B ikImpl hh tiImpl de matrixInProof_6 m p hB => ?_⟩
  have hValuePos_3 := hh.1
  obtain ⟨T, t1, t2, t3Impl⟩ := contDiffAtEqFderiv_2 (Module.finrank ℚ k) B hValuePos_3
  replace he := he T _ (by positivity) t2
  have prodEvalIdentity : B ≤ T := by omega
  obtain ⟨k', k1Impl, k2Impl, k3, k4⟩ := aevalLeMul y k U t x B ikImpl tiImpl de m p hB
  replace k2Impl := k2Impl.trans (Nat.pow_le_pow_left (Nat.add_le_add_right t3Impl 2) dvdRflAlg)
  obtain ⟨B', b1Impl, b2Impl⟩ := supportEqUpdate U y B T tiImpl.1 de prodEvalIdentity
  obtain ⟨δ, N, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := (el x m.1 t B (AdelicGaloisAction.LeAddOneMapMonoTheory.polynomialNeEval p)).2 hB
  replace n1 := n1.trans (Nat.pow_le_pow_left (Nat.add_le_add_right prodEvalIdentity 2) c2)
  have optionEquivLeftEqPolynomial := (addBound_3 D U y tiImpl.1).2.2.2.1
  obtain ⟨hSubringIdentity_2, e⟩ := (dimInProof_3 D _ y optionEquivLeftEqPolynomial).1 x m
  have iso := idealIsGeneral n2Impl toNNRealSubmodule
  have fx := evalIdentity_81 (fun b => (addLePow b).2) (AdelicGaloisAction.LeAddOneMapMonoTheory.polynomialNeEval p)
  obtain ⟨i₀, n : _ ≠ (0 : ℂ)⟩ := Function.ne_iff.1 (b.model.ne x m.1)
  have := etaleLam D 3 _ _ _ three_pos dvd_rfl b _ x δ i₀ hSubringIdentity_2 iso fx (Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 (by
      refine Algebra.adjoin_induction (p := fun a _ => ∀ v ∈ D.cenImpl U, a *ᵥ v ∈ D.cenImpl U) (by rintro _ rfl; exact optionEquivLeftEqPolynomial.2.1 _ p.1)
        (fun r v a => ?_) (fun _ _ _ _ a a' v s => by rw [add_mulVec]; exact add_mem (a v s) (a' v s))
        (fun _ _ _ _ a a' v s => by rw [← mulVec_mulVec]; exact a _ (a' v s)) powBoundInProof_3
      rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
      exact Submodule.smul_mem _ _ a)) (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2
        ((isUnit_iff_isUnit_det _).2 toNNRealSubmodule.2.1.isUnit)) _).finrank_eq.le)
    (fun a s z => p.2 a s (by rw [mulVecDotProductEq, (addLePow a).1 z, neg_zero])) n
  rw [e, matrixIdentity_28 m] at this
  obtain ⟨I, hI⟩ := this
  have addBound_2 : ∀ i, Tendsto ((S.C D).θ 3 · i) (𝓝[D.X] x) _ := fun i => ((ho D).2.1 _ (b.differentiableAtGtTop i).1).1 x m.1
  have le : 𝓝[D.submoduleSubmodule (D.cenImpl U) y] x ≤ 𝓝[D.X] x := nhdsWithin_mono _ (Set.sep_subset _ _)
  have hTendstoIdentity_9 : Tendsto (aevalIff_2 δ) (𝓝[D.X] x) (𝓝[D.X] (aevalIff_2 δ x)) :=
    (continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin n2Impl.2
  rw [fx] at hTendstoIdentity_9
  have x1 : ∀ i μ, |(X i : MvPolynomial (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3)) ℤ).coeff μ| ≤ 1 := fun i μ => by
    rw [X, coeff_monomial]; split_ifs <;> simp
  have hCardEqPolynomialIdentity : 2 ≤ β T := hβ T ▸ le_add_self
  obtain ⟨s, s0, s1, s2⟩ := hs k' (SiegelModularVarieties.F.totalDegreeEqAeval ((S.C D).θ 3) i₀ x) ((T + β T + 2) ^ ofNatCond + ((T + β T + 2) ^ ofNatCond + 2) ^ ofNatCond_2 : ℕ) k3.2.1
    (Nat.cast_nonneg _) fun j => ⟨k3.2.2.2 j i₀, by
      obtain ⟨P, p1, p2, p3Impl, primrecGtPair⟩ := sl y k η _ δ (β T) B' N _ i₀ i₀ (fun i => (_root_.finSuccEquiv _ i).elim (X (.inl j)) fun l =>
        X (.inl (I l)) - X (.inr (I l))) ikImpl hh optionEquivLeftEqPolynomial b2Impl n2Impl toNNRealSubmodule (dg y U B _ tiImpl.1 de matrixInProof_6 (by have := toNNRealSubmodule.1; positivity) (dvd_mul_right _ _))
        (by rw [hβ]; refine le_add_right ?_; gcongr) fun i => by
          cases _root_.finSuccEquiv _ i with
          | none => exact ⟨(totalDegree_X _).trans_le (by omega), fun μ => (x1 _ μ).trans (by omega)⟩
          | some l => exact ⟨(totalDegree_sub _ _).trans (by simp only [totalDegree_X]; omega), fun μ => by
              rw [Option.elim, coeff_sub]; exact (abs_sub _ _).trans ((add_le_add (x1 _ μ) (x1 _ μ)).trans (by omega))⟩
      have ξ : (Module.finrank ℚ k + η + β T + 2) ^ ofNatCond ≤ ((T + β T + 2) ^ ofNatCond : ℕ) := by
        push_cast
        exact pow_le_pow_left₀ (by positivity) (by linarith [B.cast_nonneg (α := ℝ)]) _
      refine (lo _ _ _ (fun z => SiegelModularVarieties.F.totalDegreeEqAeval ((S.C D).θ 3) i₀ z j) _ _ _ _ (rename (_root_.finSuccEquiv _) P) (((addBound_2 j).div (addBound_2 i₀) n).mono_left le)
        hI ((map_ne_zero_iff _ (rename_injective _ (_root_.finSuccEquiv _).injective)).2 p1) ((totalDegree_rename_le _ _).trans
          (Nat.cast_le.1 (p2.trans ξ))) (Nat.cast_nonneg _) (fun μ => ?_) ?_).imp fun d a => ⟨a.1, fun v u => W.ConsInjectiveIffLinearIndependentTheory.mono (a.2 v u) (by
            exact_mod_cast Nat.add_le_add_left (hC _ minpolyIdentityLeFinrank _) _)⟩
      · obtain ⟨μ, rfl⟩ := Finsupp.mapDomain_surjective (_root_.finSuccEquiv _).surjective μ
        exact (coeff_rename_mapDomain _ (_root_.finSuccEquiv _).injective P μ).symm ▸ W.ConsInjectiveIffLinearIndependentTheory.mono (p3Impl μ) ξ
      · filter_upwards [self_mem_nhdsWithin, le ((addBound_2 i₀).eventually_ne n), le (((addBound_2 i₀).comp hTendstoIdentity_9).eventually_ne n)] with z u v w
        rw [eval_rename, ← primrecGtPair z u v w]
        exact congrArg (eval · P) (funext fun i => by rw [Function.comp_apply]; cases _root_.finSuccEquiv _ i <;> simp)⟩
  refine ⟨k', k1Impl, (Nat.cast_le.2 (k2Impl.trans le_self_add)).trans he, k3, ⟨by positivity, s / (S.C D).θ 3 x i₀,
    div_ne_zero (Nat.cast_ne_zero.2 s0.ne') n, fun i => ?_⟩, k4⟩
  rw [div_mul_comm, mul_comm]
  refine ⟨mul_mem (natCast_mem _ s) (k3.2.2.2 i i₀), (s2 i).1, fun σ => ?_⟩
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul ((Real.log_le_iff_le_exp (Nat.cast_pos.2 s0)).1 s1) ((s2 i).2 σ) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← two_mul]
  refine Real.exp_le_exp.2 (le_trans ?_ ((Nat.cast_le.2 le_add_self).trans he))
  norm_cast
  gcongr
end PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory
