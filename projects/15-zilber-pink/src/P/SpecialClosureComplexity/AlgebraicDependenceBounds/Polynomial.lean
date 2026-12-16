import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.FintypeLinearCombinationInjectiveHasDerivAt
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.Tower2
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.MonSupport

set_option autoImplicit false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.ValuationSubringOverCondition
open Matrix MvPolynomial PureShimura.W.LtPowSelfAddOneLeExpTheory PureShimura.AlgebraicCoordinates.K
open W (PowLePowRightOneLeTwoCondition CardCondition SubmoduleMvPolynomialCondition AlgebraicIndependentIntermediate SubringLamCondition_2)
variable {A κ : Type} {Y : Set A} {k k' : ℕ} {a : A → κ → ℂ} {f : A → ℂ}

def polynomialInProof_5 (Y : Set A) (k : ℕ) (f : A → ℂ) : Y → Polynomial ℂ := fun y => Polynomial.X ^ k * Polynomial.C (f y)
theorem evalIdentity_35 (h : W.Int Y Set.univ k f a) : IsIntegral (coneImpl Y 1 a).range (polynomialInProof_5 Y k f) :=
  let ⟨P, m, e⟩ := monicEqZero_9 h; ⟨P.map (coneImpl Y 1 a).rangeRestrict.toRingHom, m.map _, (Polynomial.eval₂_map _ _ _).trans e⟩
theorem evalEqZero_21 (h : IsIntegral (coneImpl Y 1 a).range (polynomialInProof_5 Y k f)) : W.Int Y Set.univ k f a := by
  obtain ⟨p, hp, he⟩ := h
  choose q hq using fun m => (p.coeff m).2
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul, Finset.sum_range] at he
  generalize p.natDegree = N at he
  have lt := Polynomial.degree_sum_fin_lt fun m : Fin N => homogeneousComponent ((N - m) * k) (q m)
  refine ⟨_, Polynomial.monic_X_pow_add lt, fun m => ⟨?_, fun _ => trivial⟩, fun y hy => ?_⟩
  · rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]), Polynomial.natDegree_X_pow, Polynomial.coeff_add,
      Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow]
    refine .add ?_ (.sum _ _ _ fun i _ => ?_)
    · split_ifs with e
      exacts [by simpa [e] using isHomogeneous_one κ ℂ, isHomogeneous_zero _ _ _]
    · rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with e
      exacts [e ▸ homogeneousComponent_isHomogeneous _ _, isHomogeneous_zero _ _ _]
  · have := congrArg (fun F : Y → Polynomial ℂ => (F ⟨y, hy⟩).coeff (N * k)) he
    simp only [Pi.add_apply, Finset.sum_apply, Polynomial.coeff_add, Polynomial.finset_sum_coeff, Pi.mul_apply, Pi.pow_apply, polynomialInProof_5, mul_pow,
      ← pow_mul, ← Polynomial.C_pow, ← mul_assoc, Polynomial.coeff_mul_C, mul_comm k, Polynomial.coeff_X_pow_self, one_mul] at this
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    refine (add_comm _ _).trans (Eq.trans (congrArg (· + _) (Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_)) this)
    rw [show N * k = (N - m) * k + m * k by rw [← add_mul, Nat.sub_add_cancel m.2.le], Polynomial.coeff_mul_X_pow]
    exact (coneEqEval Y 1 a (q m) ⟨y, hy⟩ _).symm.trans (congrArg (fun F : Y → Polynomial ℂ => (F ⟨y, hy⟩).coeff _) (hq m))
theorem univInProof_26 {r : ℕ} {u : A → Fin r → ℂ} (h : ∀ l, W.Int Y Set.univ k (u · l) a) {c : ℂ} (c0 : c ≠ 0) {x} (e : ∀ y ∈ Y, c * f y = x ⬝ᵥ u y) :
    W.Int Y Set.univ k f a := evalEqZero_21 <| by
  convert IsIntegral.sum (s := Finset.univ) _ fun l _ => (evalIdentity_35 (h l)).smul (c⁻¹ * x l) using 1
  funext y
  simp only [polynomialInProof_5, (eq_inv_mul_iff_mul_eq₀ c0).2 (e y y.2), dotProduct, Finset.mul_sum, map_sum, Finset.sum_apply, Pi.smul_apply,
    Polynomial.smul_eq_C_mul, map_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem univGt_5 (h : W.Int Y Set.univ k f a) {ρ : ℂ} (n : ρ ≠ 0) : W.Int Y Set.univ k f fun y => ρ • a y := by
  obtain ⟨P, m, h, e⟩ := h
  refine ⟨P.map (aeval fun o => C ρ⁻¹ * X o : MvPolynomial κ ℂ →ₐ[ℂ] MvPolynomial κ ℂ).toRingHom, m.map _, fun j => ⟨?_, fun _ => trivial⟩, fun y u => ?_⟩
  · rw [m.natDegree_map, Polynomial.coeff_map]
    exact one_mul (_ * k) ▸ (h j).1.aeval _ fun o => isHomogeneous_C_mul_X _ o
  · rw [Polynomial.eval₂_map, ← e y u]
    congr 1
    exact ringHom_ext (by simp) (by simp [n])
theorem valueEqZero_463 (h : W.Int Y Set.univ k f a) (mvPolynomialInProof : 0 < k) {y : A} (u : y ∈ Y) (z : a y = 0) : f y = 0 := by
  obtain ⟨P, m, h, e⟩ := h
  have := e y u
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, z, Finset.sum_eq_zero fun j l =>
    mul_eq_zero_of_left ((RingHom.congr_fun eval_zero _).trans ((h j).1.coeff_eq_zero (by
      rw [map_zero]; exact (Nat.mul_pos (Nat.sub_pos_of_lt (Finset.mem_range.1 l)) mvPolynomialInProof).ne))) _, zero_add] at this
  exact pow_eq_zero_iff'.1 this |>.1
theorem comapEqValuation {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] {e : ℕ} {x : κ → R} {F : Fin e → R} (i : AlgebraicIndependent ℂ F)
    (h : ∀ r : R, IsIntegral (Algebra.adjoin ℂ (Set.range x)) r) : ∃ J : Fin e → κ, AlgebraicIndependent ℂ fun j => x (J j) := by
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) R := ⟨fun r => (h r).isAlgebraic⟩
  obtain ⟨t, existsSubalgebraIsAlgebraic, ht⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range x)
  obtain ⟨ι⟩ := (Cardinal.le_def _ _).1 (i.cardinalMk_le_trdeg.trans ht.cardinalMk_eq_trdeg.ge)
  choose J hJImpl using fun j => existsSubalgebraIsAlgebraic (ι j).2
  exact ⟨J, (funext hJImpl).symm ▸ ht.1.comp ι ι.injective⟩
theorem adjoinEqTop {e : ℕ} {b : A → Fin e → ℂ} (mvPolynomialInProof : 0 < k) (hValuePos_43 : 0 < k') (ne : Y.Nonempty)
    (ir : MvPolynomialEvalCondition_6 Y (Sum.elim 1 fun _ => k') fun y => Sum.elim (a y) fun j => b y j ^ k) (hb : AlgebraicIndependentIntermediate Y b)
    (hi : ∀ j, W.Int Y Set.univ k' (b · j ^ k) a) : ∃ J : Fin e → κ, AlgebraicIndependentIntermediate Y fun y => a y ∘ J := by
  haveI := W.LtPowSelfAddOneLeExpTheory.mvPolynomialEqAdjoin ir ne
  set φ := coneImpl Y (Sum.elim 1 fun _ => k') fun y => Sum.elim (a y) fun j => b y j ^ k with piTensorProductInProof
  have ev : ∀ {τ : Type} (g : τ → κ ⊕ Fin e) P, (aeval (fun o => φ.rangeRestrict (X (g o))) P).1 = coneImpl Y (Sum.elim 1 (fun _ => k') ∘ g)
      (fun y => Sum.elim (a y) (fun j => b y j ^ k) ∘ g) P := fun g P =>
    (comp_aeval_apply (fun o => φ.rangeRestrict (X (g o))) φ.range.val P).trans (congrArg (aeval · P) (funext fun o => aeval_X _ (g o)))
  have fractionRingMvPolynomial_13 : AlgebraicIndependent ℂ fun j => φ.rangeRestrict (X (.inr j)) := algebraicIndependent_iff.2 fun P z => by
    have z : coneImpl Y (fun _ => k') (fun y j => b y j ^ k) P = 0 := (ev .inr P).symm.trans (congrArg _ z)
    have c : ∀ y P, Polynomial.expand ℂ k' (coneImpl Y 1 b (expand k P) y) = Polynomial.expand ℂ k (coneImpl Y (fun _ => k') (fun y j => b y j ^ k) P y) :=
      fun y P => by
        induction P using MvPolynomial.induction_on with
        | C c => simp [coneImpl]
        | add _ _ i i' => simp only [map_add, Pi.add_apply, i, i']
        | mul_X _ j i => simp only [map_mul, Pi.mul_apply, i]; refine congrArg _ ?_; simp only [coneImpl, expand_X, map_pow, aeval_X, Pi.pow_apply, map_mul,
            Polynomial.expand_X, Polynomial.expand_C, Pi.one_apply]; ring
    refine expand_injective mvPolynomialInProof ((sum_homogeneousComponent _).symm.trans ((Finset.sum_eq_zero fun j _ => hb j _
      (homogeneousComponent_isHomogeneous _ _) fun y u => (coneEqEval Y 1 b _ ⟨y, u⟩ j).symm.trans ?_).trans (map_zero _).symm))
    rw [(Polynomial.expand_eq_zero hValuePos_43).1 ((c ⟨y, u⟩ P).trans (by rw [z, Pi.zero_apply, map_zero])), Polynomial.coeff_zero]
  set s := Set.range fun i => φ.rangeRestrict (X (.inl i))
  have it : ∀ x : φ.range, IsIntegral (Algebra.adjoin ℂ s) x := fun x => by
    obtain ⟨P, rfl⟩ := φ.rangeRestrict_surjective x
    induction P using MvPolynomial.induction_on with
    | C c => exact (φ.rangeRestrict.commutes c).symm ▸ isIntegral_algebraMap (x := algebraMap ℂ (Algebra.adjoin ℂ s) c)
    | add _ _ i i' => exact map_add φ.rangeRestrict _ _ ▸ i.add i'
    | mul_X _ o i =>
      rw [map_mul]
      refine i.mul ?_
      rcases o with o | o
      · exact isIntegral_algebraMap (x := (⟨_, Algebra.subset_adjoin ⟨o, rfl⟩⟩ : Algebra.adjoin ℂ s))
      · obtain ⟨P, m, z⟩ := monicEqZero_9 (hi o)
        refine ⟨P.map (aeval fun i => ⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : _ →ₐ[ℂ] Algebra.adjoin ℂ s).toRingHom, m.map _, Subtype.ext ?_⟩
        rw [Polynomial.eval₂_map]
        refine (Polynomial.hom_eval₂ _ _ φ.range.val.toRingHom _).trans (Eq.trans ?_ z)
        congr 1
        · exact RingHom.ext fun Q => (congrArg Subtype.val (comp_aeval_apply _ (Algebra.adjoin ℂ s).val Q)).trans (ev .inl Q)
        · exact aeval_X _ _
  obtain ⟨J, hJImpl⟩ := comapEqValuation fractionRingMvPolynomial_13 it
  refine ⟨J, fun j P h z => algebraicIndependent_iff.1 hJImpl P ?_⟩
  exact Subtype.ext ((ev (.inl ∘ J) P).trans (funext fun y => (aevalEqPolynomial_4 Y 1 (fun y => a y ∘ J) h y).trans (by rw [z y y.2]; simp)))
theorem evalIff [Fintype κ] {ι : Type} [Fintype ι] {d : ι → ℂ} {U T : ℝ} (U0Impl : 0 ≤ U) (l : Fintype.card ι ≤ T) (h : ∀ o, PowLePowRightOneLeTwoCondition U (d o)) :
    PowLePowRightOneLeTwoCondition (T * U) (∏ o, d o) ∧ ∀ o, SubmoduleMvPolynomialCondition Y U k (fun y => d o * f y) a → SubmoduleMvPolynomialCondition Y (U + T * U) k (fun y => (∏ o, d o) * f y) a := by
  classical
  have p : ∀ s : Finset ι, PowLePowRightOneLeTwoCondition (T * U) (∏ o ∈ s, d o) := fun s => W.ConsInjectiveIffLinearIndependentTheory.mono (W.ConsInjectiveIffLinearIndependentTheory.inlMemInr s d _ fun o _ => h o) (by
    rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 s.card_le_univ).trans l) U0Impl)
  refine ⟨p _, fun o u => ?_⟩
  simpa only [← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ o)] using
    (W.BaseChangeLmulCharpolyBaseChangeTheory.mvPolynomialLin _ _ κ _ _ _ _ 1 _ _ 0 one_pos u).2.2.2.1 _ (p (Finset.univ.erase o))

theorem finrankBound : YUConditionCondition_2 := fun colIdentity li n => by
  obtain ⟨c₁, li⟩ := li n
  choose c₂ pderivGt using rel
  obtain ⟨c, hc⟩ := SpecialClosureComplexity.PrimrecPredEncCondition.evalLePow_4 ((1 + .X) * (4 * ((2 * .X ^ 2 + 2 * .X) ^ c₁ + .X + .X ^ (1 + n ^ 2 + 2 * n)) + .X) ^ ∑ e ∈ Finset.range (n + 1), c₂ e +
    (.X * (.X ^ (1 + n ^ 2 + 2 * n) + .X) ^ ∑ e ∈ Finset.range (n + 1), c₂ e + 2 * .X ^ 2))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] at hc
  refine ⟨c, fun D r M w z Δ totalDegreeIffEval constantZeroMvPolynomial E k k' m m' r' a b u S B constantZeroImpl mvPolynomialInProof hValuePos_43 hAddIdentity_32 starIdentity_2 fa fb valuationEqOne_8 sp it ⟨I, ib⟩ b0Impl hS => ?_⟩
  obtain ⟨β, hβ⟩ := (colIdentity D).1
  obtain ⟨cd, ch⟩ := ex colIdentity hβ
  have M0 := E.pos.2.1
  have y0Impl : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have en : W.existsFderivContDiff D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans totalDegreeIffEval
  have cl := Finset.single_le_sum (f := c₂) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le en))
  have hZImpl : ∀ j ≤ (Δ + 2) ^ 2, Δ * M ^ D.n ^ 2 * j ^ W.existsFderivContDiff D ≤ (Δ + 2) ^ (1 + n ^ 2 + 2 * n) := fun j l => by
    rw [pow_add, pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left totalDegreeIffEval 2)))) ((Nat.pow_le_pow_left l _).trans (Nat.pow_le_pow_right (by positivity) en))
  generalize ∑ e ∈ Finset.range (n + 1), c₂ e = c₃ at hc cl
  generalize 1 + n ^ 2 + 2 * n = g at hc hZImpl
  have d0 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have h0 : (Δ + 2) * ((Δ + 2) ^ g + (Δ + 2)) ^ c₃ + 2 * (Δ + 2) ^ 2 ≤ (Δ + 2) ^ c := by
    exact_mod_cast (le_add_of_nonneg_left (by positivity)).trans (hc (Δ + 2) (by linarith))
  have h1 := (le_add_of_nonneg_right (by positivity)).trans (hc (Δ + B + 2) (by linarith))
  have sqrtInProof_3 : (Δ + 2 : ℝ) ≤ Δ + B + 2 := by linarith
  have hPowEqLeMulOfOneLeLeft : B ≤ Δ + B + 2 := by linarith
  generalize Δ + B + 2 = T at h1 sqrtInProof_3 hPowEqLeMulOfOneLeLeft ⊢
  have powerSeries : 0 ≤ T := constantZeroImpl.trans hPowEqLeMulOfOneLeLeft
  have sqrtInProof_5 : (((Δ + 2) ^ g : ℕ) : ℝ) ≤ T ^ g := by push_cast; gcongr
  have kkImpl : k * k' + 1 ≤ (Δ + 2) ^ 2 := by have := Nat.mul_le_mul (show k ≤ Δ by omega) (show k' ≤ Δ by omega); nlinarith
  have primeInProof : ∀ l, D.subringInProof_4 M (k * k') (u · l) := fun l => (sp _).2 ⟨Pi.single l 1, by simp⟩
  have hAdjoinEqTop_2 : (r' : ℝ) ≤ T ^ g := (Nat.cast_le.2 ((E.dim M _ r' (fun l y => u y l) M0 primeInProof valuationEqOne_8).trans (hZImpl _ kkImpl))).trans sqrtInProof_5
  have p1 : 0 ≤ (2 * T ^ 2 + 2 * T) ^ c₁ := by positivity
  have p2 : 0 ≤ T ^ g := by positivity
  have line : ∀ k₁ k₂ m (a : _ → Fin m → ℂ), k₂ * k₁ = k * k' → k₂ + m ≤ Δ → (∀ i, D.subringInProof_4 M k₁ (a · i)) → (∀ y ∈ D.X, a y ≠ 0) →
      (∀ y ∈ S, CardCondition B (a y)) → ∃ (l : ℂ) (α : Fin m → Fin r' → ℂ), l ≠ 0 ∧ (∀ j i, PowLePowRightOneLeTwoCondition ((2 * T ^ 2 + 2 * T) ^ c₁) (α j i)) ∧
        ∀ y ∈ D.X, ∀ j, l * a y j ^ k₂ = α j ⬝ᵥ u y := fun k₁ k₂ m a e l fa a0 hp => by
    have n : ∀ y ∈ D.X, (fun j => a y j ^ k₂) ≠ 0 := fun y v z => a0 y v (funext fun j => (pow_eq_zero_iff'.1 (congrFun z j)).1)
    have l : (k₂ + m : ℝ) ≤ Δ := by exact_mod_cast l
    have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have m1 : (0 : ℝ) ≤ k₂ := k₂.cast_nonneg
    obtain ⟨c, α, c0, h, q⟩ := li D r M w z Δ totalDegreeIffEval constantZeroMvPolynomial E _ r' m u (fun y j => a y j ^ k₂) (fun y j => a y j ^ k₂) (k * k') S (T * T) (by positivity)
      ⟨starIdentity_2.1, fun j v => starIdentity_2.2 j (by omega)⟩ primeInProof valuationEqOne_8 (fun j => ⟨e ▸ subringGtPow (fa j) k₂, (sp _).1 (e ▸ subringGtPow (fa j) k₂)⟩)
      (fun y v => ⟨n y v, 1, (one_smul _ _).symm⟩) ⟨_, y0Impl, n _ y0Impl⟩ fun y v => ⟨(hS y v).2.2.imp_right (.imp fun _ h => h.imp_right fun h i =>
        W.ConsInjectiveIffLinearIndependentTheory.mono (h i) (by nlinarith)), fun z => ⟨z, (hp y v).2.elim fun s h => ⟨s ^ k₂, pow_ne_zero _ h.1, fun i =>
          W.ConsInjectiveIffLinearIndependentTheory.mono (mul_pow s _ _ ▸ W.ConsInjectiveIffLinearIndependentTheory.pow (h.2 i) k₂) (mul_le_mul (by linarith) hPowEqLeMulOfOneLeLeft constantZeroImpl powerSeries)⟩⟩⟩
    have : ((k * k' : ℕ) : ℝ) ≤ T ^ 2 := (Nat.cast_le.2 (Nat.le_of_succ_le kkImpl)).trans (by push_cast; gcongr)
    exact ⟨c, α, c0, fun j i => W.ConsInjectiveIffLinearIndependentTheory.mono (h j i) (pow_le_pow_left₀ (by positivity) (by linarith [pow_two T]) _), q⟩
  obtain ⟨l, γ, analyticAtInProof, hγ, eγ⟩ := line k' k m' b rfl (by omega) fb b0Impl fun y v => (hS y v).2.1
  obtain ⟨l', α, hValueNeZero_32, hα, eα⟩ := line k k' m a (mul_comm _ _) (by omega) fa (fun y v z => b0Impl y v (funext fun j => (pow_eq_zero_iff'.1
    (valueEqZero_463 (univInProof_26 (fun i => (it i).1) analyticAtInProof fun y v => eγ y v j) hValuePos_43 v z)).1)) fun y v => (hS y v).1
  obtain ⟨ρ, hElimIdentity_5⟩ := IsAlgClosed.exists_pow_nat_eq (l' / l) hValuePos_43
  have eα : ∀ y ∈ D.X, ∀ j, l * (ρ • a y) j ^ k' = α j ⬝ᵥ u y := fun y v j => by
    rw [← eα y v, Pi.smul_apply, smul_eq_mul, mul_pow, hElimIdentity_5]; field_simp
  have ia := fun i => univGt_5 (it i).1 (ρ := ρ) fun z => div_ne_zero hValueNeZero_32 analyticAtInProof (by rw [← hElimIdentity_5, z, zero_pow hValuePos_43.ne'])
  have fa : ∀ i, D.subringInProof_4 M k fun y => (ρ • a y) i := fun i => subringGtMul_2 ρ (fa i)
  generalize (2 * T ^ 2 + 2 * T) ^ c₁ = V at p1 h1 hα hγ
  have mulMemOfReal : ∀ k k' m (f : _ → ℂ) (b : _ → Fin m → ℂ) α (γ : Fin m → Fin r' → ℂ), 0 < k → 0 < k' → k + k' + m ≤ Δ → D.subringInProof_4 M (k' * k) f →
      (∀ j, D.subringInProof_4 M k' (b · j)) → (∀ i, W.Int D.X Set.univ k (u · i) b) → (∃ I : Fin (W.existsFderivContDiff D + 1) → _, AlgebraicIndependentIntermediate D.X fun y => b y ∘ I) →
      (∀ i, PowLePowRightOneLeTwoCondition V (α i)) → (∀ j i, PowLePowRightOneLeTwoCondition V (γ j i)) → (∀ y ∈ D.X, l * f y = α ⬝ᵥ u y) → (∀ y ∈ D.X, ∀ j, l * b y j ^ k = γ j ⬝ᵥ u y) →
      ∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition ((4 * (V + T + T ^ g) + T) ^ c₃) d ∧ SubmoduleMvPolynomialCondition D.X ((4 * (V + T + T ^ g) + T) ^ c₃) k (fun y => d * f y) b :=
    fun k k' m f b α γ mvPolynomialInProof hValuePos_43 hAddIdentity_32 rangeIdentity_3 fb it ib hα hγ eα eγ => by
    obtain ⟨d, hslInProof, h, h'⟩ := pderivGt _ _ _ D.X f b k ((Δ + 2) ^ g) (r' + (V + B)) (by positivity) (ch.smImpl E M0 hValuePos_43 (by
      rintro (_ | o); exacts [rangeIdentity_3, (mul_one k').symm ▸ fb o]) starIdentity_2 (le_trans (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) cl))) (le_self_add.trans h0)) (fun y v => by
      obtain ⟨s, s0, hs⟩ := (hS y v).2.2.2
      obtain ⟨t, etaleLam⟩ := IsAlgClosed.exists_pow_nat_eq (s * l) mvPolynomialInProof
      have q : ∀ x α, (∀ i, PowLePowRightOneLeTwoCondition V (α i)) → l * x = α ⬝ᵥ u y → PowLePowRightOneLeTwoCondition (r' + (V + B)) (t ^ k * x) := fun x α h e => by
        rw [etaleLam, mul_assoc, e, ← smul_eq_mul, ← dotProduct_smul]; exact matrixInProof_25.inlIdentity_2 h hs
      refine ⟨t, fun z => mul_ne_zero s0 analyticAtInProof (by rw [← etaleLam, z, zero_pow mvPolynomialInProof.ne']), ?_⟩
      rintro (_ | o)
      exacts [q _ _ hα (eα y (starIdentity_2.1 v)), matrixInProof_25.pNeNatDegree mvPolynomialInProof (by positivity) (by simpa [mul_pow] using q _ _ (hγ o) (eγ y (starIdentity_2.1 v) o))])
      (hZImpl _ (by nlinarith))) ib (univInProof_26 it analyticAtInProof eα)
    have hAddIdentity_32 : (k + k' + m : ℝ) ≤ Δ := by exact_mod_cast hAddIdentity_32
    have le := (pow_le_pow_left₀ (by positivity) (show (((Δ + 2) ^ g : ℕ) : ℝ) + k + Fintype.card (Fin m) + (r' + (V + B)) + 2 ≤
      4 * (V + T + T ^ g) + T by rw [Fintype.card_fin]; linarith [k'.cast_nonneg (α := ℝ)]) (c₂ (W.existsFderivContDiff D))).trans (pow_le_pow_right₀ (by linarith) cl)
    exact ⟨d, hslInProof, W.ConsInjectiveIffLinearIndependentTheory.mono h le, dimBound_4 h' le⟩
  choose d n1 h2 h3 using fun i => mulMemOfReal k k' m' _ b _ γ mvPolynomialInProof hValuePos_43 (by omega) (subringGtPow (fa i) k') fb (fun i => (it i).2) ⟨I, ib⟩ (hα i) hγ
    (fun y v => eα y v i) eγ
  have subringInProof_8 : ∀ o, D.subringInProof_4 M (k * Sum.elim (1 : Fin m → ℕ) (fun _ => k') o) fun y => Sum.elim (ρ • a y) (fun j => (b y ∘ I) j ^ k) o := by
    rintro (o | o); exacts [(mul_one k).symm ▸ fa o, subringGtPow (fb _) k]
  choose d' n2Impl h4 h5 using fun j => mulMemOfReal k' k m _ (fun y => ρ • a y) _ α hValuePos_43 mvPolynomialInProof (by omega) (subringGtPow (fb j) k) fa ia (adjoinEqTop mvPolynomialInProof hValuePos_43 ⟨_, y0Impl⟩
    (fun j j' P P' p p' e => ch.vanishingIdealEqIdeal_2 (subringGtEval subringInProof_8 p).1.1 (subringGtEval subringInProof_8 p').1.1 fun y v => (map_mul _ _ _).symm.trans (e y v)) ib
      fun j => univInProof_26 ia analyticAtInProof fun y v => eγ y v (I j)) (hγ j) hα (fun y v => eγ y v j) eα
  have U0Impl : 0 ≤ (4 * (V + T + T ^ g) + T) ^ c₃ := by positivity
  have hAddIdentity_32 : (m + m' : ℝ) ≤ Δ := by exact_mod_cast (by omega : m + m' ≤ Δ)
  have sc := fun κ [Fintype κ] k a f => @evalIff _ κ D.X k a f _ _ _ (Sum.elim d d') _ T U0Impl (by simp; linarith) (by rintro (o | o); exacts [h2 o, h4 o])
  rw [add_mul, one_mul] at h1
  exact ⟨_, ρ, Finset.prod_ne_zero_iff.2 (by rintro (o | o) -; exacts [n1 o, n2Impl o]), W.ConsInjectiveIffLinearIndependentTheory.mono (sc _ 0 b 0).1 (by linarith),
    fun i => dimBound_4 ((sc _ _ _ _).2 (.inl i) (h3 i)) h1, fun j => dimBound_4 ((sc _ _ _ _).2 (.inr j) (h5 j)) h1⟩

end PureShimura.AlgebraicCoordinates.ValuationSubringOverCondition
