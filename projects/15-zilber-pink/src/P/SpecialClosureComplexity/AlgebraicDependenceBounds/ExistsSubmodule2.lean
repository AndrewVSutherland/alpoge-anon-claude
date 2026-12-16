import P.SpecialClosureComplexity.AlgebraicDependenceBounds.ExistsSubmodule6
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.ExistsSubmodule8
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.Polynomial

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.ValuationSubringOverCondition
open Matrix MvPolynomial PureShimura.W.LtPowSelfAddOneLeExpTheory PureShimura.AlgebraicCoordinates.K
open W (PowLePowRightOneLeTwoCondition CardCondition SubmoduleMvPolynomialCondition AlgebraicIndependentIntermediate SubringLamCondition_2)
theorem subringSingle {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {g a b : ℕ} (_ : g ≤ submoduleInProof_30) (_ : a ≤ submoduleInProof_30) (_ : b ≤ submoduleInProof_30) : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.PbImpl (PureShimuraBounds.A 12 submoduleInProof_30) fun x => (1 + x) * (4 * ((2 * x ^ 2 + 2 * x) ^ a + x + x ^ g) + x) ^ b +
    (x * (x ^ g + x) ^ b + 2 * x ^ 2) := by
  have primrecGtPair : ∀ j, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.PbImpl (PureShimuraBounds.A j submoduleInProof_30) fun _ => 4 := fun j => PureShimuraBounds.ContainsSpecialLinearCardCondition_7.existsIsUnitFactorial_2 factorialBoundIdentity (a := 4) (PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide))
  repeat' first | (with_reducible first | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.primrecEqAdd factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.pm factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.finrankEqSubmodule factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.toAddSubgroupAddMonoidHom factorialBoundIdentity | exact primrecGtPair _ | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationEqOne_3 factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.subInProof_7 factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.p3Impl factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.existsIsUnitFactorial_2 factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | (apply PureShimuraBounds.ValInvImpTheory.powIdentity_2; assumption) | assumption) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)
theorem replaceConstantZeroGt (colIdentity : ElimMvPolynomialCondition) {n c₁ c₃ c : ℕ} (li : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : W.ElimIsHomogeneousCondition => h n) c₁) {c₂ : ℕ → ℕ} (pderivGt : ∀ e, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : W.MvPolynomialCardCondition => h e) (c₂ e))
    (cl : ∀ e ≤ n, c₂ e ≤ c₃) (hc : ∀ x : ℝ, 2 ≤ x → (1 + x) * (4 * ((2 * x ^ 2 + 2 * x) ^ c₁ + x + x ^ (1 + n ^ 2 + 2 * n)) + x) ^ c₃ +
      (x * (x ^ (1 + n ^ 2 + 2 * n) + x) ^ c₃ + 2 * x ^ 2) ≤ x ^ c) : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : W.MvPolynomialExpCondition => h n) c := by
  replace li := fun D => li D
  refine fun D r M w z Δ totalDegreeIffEval constantZeroMvPolynomial E k k' m m' r' a b u S B constantZeroImpl mvPolynomialInProof hValuePos_43 hAddIdentity_32 starIdentity_2 fa fb valuationEqOne_8 sp it ⟨I, ib⟩ b0Impl hS => ?_
  obtain ⟨β, hβ⟩ := (colIdentity D).1
  obtain ⟨cd, ch⟩ := ex colIdentity hβ
  have M0 := E.pos.2.1
  have y0Impl : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have en : W.existsFderivContDiff D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans totalDegreeIffEval
  replace cl := cl _ en
  have hZImpl : ∀ j ≤ (Δ + 2) ^ 2, Δ * M ^ D.n ^ 2 * j ^ W.existsFderivContDiff D ≤ (Δ + 2) ^ (1 + n ^ 2 + 2 * n) := fun j l => by
    rw [pow_add, pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left totalDegreeIffEval 2)))) ((Nat.pow_le_pow_left l _).trans (Nat.pow_le_pow_right (by positivity) en))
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
theorem existsSubmodule_16 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (colIdentity : ElimMvPolynomialCondition) {n : ℕ} (h : n ≤ submoduleInProof_30) : ∃ c ≤ PureShimuraBounds.A 18 submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : W.MvPolynomialExpCondition => h n) c := by
  obtain ⟨c₁, a, li⟩ := existsSubmodule_21 factorialBoundIdentity colIdentity h
  have g : 1 + n ^ 2 + 2 * n ≤ PureShimuraBounds.A 5 submoduleInProof_30 := by clear a li; repeat' first | (with_reducible first | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.primrecEqAdd factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.pm factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.finrankEqSubmodule factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.toAddSubgroupAddMonoidHom factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationEqOne_3 factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.subInProof_7 factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.p3Impl factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.existsIsUnitFactorial_2 factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | (apply PureShimuraBounds.ValInvImpTheory.powIdentity_2; assumption) | assumption) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)
  exact (PureShimuraBounds.ContainsSpecialLinearCardCondition_7.filterInProof_4 (j := 13) (k := 5) (PureShimuraBounds.ContainsSpecialLinearCardCondition_7.powBoundInProof_76 (PureShimuraBounds.ValInvImpTheory.factorialBound factorialBoundIdentity) (subringSingle (PureShimuraBounds.ValInvImpTheory.factorialBound factorialBoundIdentity) g a le_rfl))).imp fun c p => ⟨p.1, replaceConstantZeroGt colIdentity li W.LtPowSelfAddOneLeExpTheory.powGt_64
    (fun e l => by have := l.trans h; clear p g a li; repeat' first | (with_reducible first | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.primrecEqAdd factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.pm factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.finrankEqSubmodule factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.toAddSubgroupAddMonoidHom factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationEqOne_3 factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.subInProof_7 factorialBoundIdentity | exact PureShimuraBounds.ContainsSpecialLinearCardCondition_7.p3Impl factorialBoundIdentity | apply PureShimuraBounds.ContainsSpecialLinearCardCondition_7.existsIsUnitFactorial_2 factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | (apply PureShimuraBounds.ValInvImpTheory.powIdentity_2; assumption) | assumption) | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)) p.2⟩
end PureShimura.AlgebraicCoordinates.ValuationSubringOverCondition
