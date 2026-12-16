import P.ExplicitAbelianVarieties.TorsionGaloisAction.AddSubgroup
import P.ExplicitAbelianVarieties.TorsionGaloisAction.LinearMapCompl
import P.ExplicitAbelianVarieties.TorsionGaloisAction.ToFunMapAdd
import P.ExplicitAbelianVarieties.TorsionGaloisAction.ExplicitBoundsCondition3

section

section
open ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

variable {K M L : intermediateFieldAlgebraicClosure_2} [NumberField K] [NumberField M] [NumberField L] {A : IrredInlCondition K}
    {e : algebraicClosureInProof →+* ℂ}
  {ε : ℚ → algebraicClosureInProof} {g l : ℕ} {X : AddMonoidEndSubmoduleAltData M e ε (Fin g)}
    {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier (Fin g)}

structure MatrixIsoLowQuotientAddGroupData (X : AddMonoidEndSubmoduleAltData M e ε (Fin g))
    (π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A) (W : Matrix n n ℂ)
    (φ : ι → ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier (Fin g)) (l : ℕ) : Prop where
  factorialBoundIdentity : KerSubmoduleIsOfFinAddOrderData A X π
  sg : IsSymmPosDefCondition W
  iso : MatrixLinMatrixConditionConstrData W X.Ω φ l
  gEqInl : ∀ x : ι → ExplicitBoundsCarrier (Fin g), ∃ a, ∀ i, φ i a = x i
  low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ submoduleInProof_55 n
  up : ∀ a ∈ submoduleInProof_55 n, ∀ i, π (l • φ i a) = 0

def SubmoduleCondition_41 (ε : ℚ → algebraicClosureInProof) (π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A) (φ : ι →
    ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier (Fin g)) (γ : algebraicClosureInProof_2 K) :
    Prop :=
  ExplicitBoundsAbelianVariety A ε γ ∧ ∃ c : ℕ, c ≠ 0 ∧
    ∀ (N : ℕ) (U : ExplicitBoundsCarrier (Fin g) →ₗ[ℚ] ExplicitBoundsCarrier (Fin g)), c ∣ N →
    (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (explicitBounds_7 a b)) = ε (explicitBounds_7 (U a) (U b))) →
    ∃ U' : ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier n, (∀ i a, φ i (U' a) = U (φ i a)) ∧
      ∀ a, 8 • a ∈ submoduleInProof_55 n → U' a - a ∈ submoduleInProof_55 n

def PrimeAlgebraicNumbersCondition_2 {C : Type} [AddCommGroup C] (w : algebraicClosureInProof_2 K → C → C) (m : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (i : algebraicClosureInProof →+* PadicAlgCl p) (γ : algebraicClosureInProof_2 K), m < p →
    ExplicitBoundsCondition_4 i 1 γ.1 →
    ∀ (N : ℕ) y, ¬ p ∣ N → N • y = 0 → w γ y = y

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end

section
open ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

variable {K M : intermediateFieldAlgebraicClosure_2} {A B C : IrredInlCondition K} {e : algebraicClosureInProof →+* ℂ} {ε : ℚ →
    algebraicClosureInProof} {g : ℕ} {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A}
variable {l : ℕ}

theorem prodIdentity_128 {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] [Fintype ι]
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ} {φ : ι → ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier n'} {N : ℕ}
      (h : MatrixLinMatrixConditionConstrData Ω Ω' φ N)
    (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) (isSymmInProof_34 : IsSymmPosDefCondition Ω') :
      ∃ T : ι → FinInProof n → FinInProof n', (∀ i a, T i (explicitBounds_6 a) = explicitBounds_6 (φ i a)) ∧
      ∀ F, DifferentiableExpCondition Ω' 1 F → DifferentiableExpCondition Ω 1 (fun a => ∏ i, F (T i a)) ∧ ∀ w,
        (∀ i, expDifferentiable 1 (explicitBounds_6 (φ i w)) F = F) →
        expDifferentiable 1 (explicitBounds_6 w) (fun a => ∏ i, F (T i a)) = fun a => ∏ i, F (T i a) := by
  choose T hT using fun i => existsBasisFunProd_2 (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, explicitBounds (T i x) (T i y) = explicitBounds x y :=
    fun x y => denseRangeInProof_4.induction_on₂
    (p := fun x y => ∑ i, explicitBounds (T i x) (T i y) = explicitBounds x y)
    (isClosed_eq (by unfold explicitBounds; fun_prop) (by
      unfold explicitBounds; fun_prop)) (fun a b => by
      simp only [hT, dotProductEq_3]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨DifferentiableExpCondition.inlMemInr mvPowerSeriesPderiv (l := fun _ => 1) (fun _ =>
    isSymmInProof_34)
    (fun _ => hu) (fun i => (T i).toLinearMap) A (fun i x => denseRangeInProof_4.induction_on
      (p := fun x => explicitBounds_3 Ω' (T i x) = A i *ᵥ explicitBounds_3 Ω x) x
      (isClosed_eq (by unfold explicitBounds_3 explicitBounds_5; fun_prop) (by
        unfold explicitBounds_3 explicitBounds_5; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun w hw => funext fun x => ?_⟩⟩
  rw [expDifferentiable, ← s, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, expInProof_3 (∑ i, f i) = ∏ i, expInProof_3 (f i) from fun f => by
      rw [expInProof_3, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT]
  exact congrFun (hw i) _

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end

section
open ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

variable {K M L : intermediateFieldAlgebraicClosure_2} [NumberField K] [NumberField M] [NumberField L] {A : IrredInlCondition K}
    {e : algebraicClosureInProof →+* ℂ}
  {ε : ℚ → algebraicClosureInProof} {g l : ℕ} {X : AddMonoidEndSubmoduleAltData M e ε (Fin g)}
    {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier (Fin g)}

theorem MatrixIsoLowQuotientAddGroupData.existsSubmoduleConditionSubmodule (z : MatrixIsoLowQuotientAddGroupData X π W φ l) :
    ∃ c θ, AlgebraicClosureMatrixExpConstrData e W c ε θ ∧ ∀ γ : algebraicClosureInProof_2 K, SubmoduleCondition_41 ε π φ γ → ∀ N : ℕ, N ≠ 0 →
      ∃ U, SubmoduleCondition_35 ε θ γ.1 N U ∧
      ∀ a, N • a ∈ submoduleInProof_55 _ → ∀ i, γ • π (φ i a) = π (φ i (U a)) := by
  classical
  have h := z.factorialBoundIdentity
  have s := z.sg
  have iso := z.iso
  obtain ⟨d₀, G, y2⟩ :
    ∃ (d : ℂ) (G : ExplicitBoundsCarrier n → algebraicClosureInProof), ∀ a, expInProof_6 W (explicitBounds_6 a) = d * e (G a) :=
    let ⟨_, _, d, _, _, k⟩ := iso.submoduleEqSum_3 s X.minpolyIdentity
    ⟨d, _, k⟩
  obtain ⟨β, hβ⟩ := algebraicClosureNeZero ⟨s, X.minpolyIdentity.ex, y2⟩ 0
  have b1Impl := submoduleMembership_13 two_ne_zero β
  generalize explicitBounds_9 β = b at b1Impl hβ
  have g0Impl : G b ≠ 0 := fun z => hβ (by simp [algebraicClosureInProof_9, z])
  obtain ⟨c, θ, minpolyIdentity, hEMembership_2⟩ : ∃ c θ, AlgebraicClosureMatrixExpConstrData e W c ε θ ∧ θ b = 1 :=
    ⟨d₀ * e (G b), fun a => G a / G b,
    ⟨s, X.minpolyIdentity.ex, fun a => by rw [y2, mul_assoc, ← map_mul, mul_div_cancel₀ _ g0Impl]⟩, div_self g0Impl⟩
  have c0 := left_ne_zero_of_mul (algebraicClosureNeZero minpolyIdentity 0).choose_spec
  have t' : EvenSubmoduleCardAddSubgroupData 2 ε θ := EvenSubmoduleCardAddSubgroupData.keyMvPolynomial e.injective (RingHom.id _) c0 (by
    convert expGt_2 s two_ne_zero using 2
    exacts [minpolyIdentity.ex _, (minpolyIdentity.polynomialMvPolynomial _).symm])
  obtain ⟨R, r₁, r₂⟩ := prodIdentity_128 iso s X.minpolyIdentity.sg
  refine ⟨c, θ, minpolyIdentity, fun γ ⟨f, k, mvPolynomialInProof, hk⟩ N inlInr_2 => ?_⟩
  have : Countable algebraicClosureInProof := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ algebraicClosureInProof := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ algebraicClosureInProof).trans (by simp))
  obtain ⟨σ, hσ⟩ := existsExplicitBounds e (e.comp (γ.1 : algebraicClosureInProof →+* algebraicClosureInProof))
  replace hσ : ∀ x, σ (e x) = e (γ.1 x) := hσ
  obtain ⟨F, f₁, f₂, f₃⟩ := h.kerAlgebraMap f
  have analyticAtInProof := iso.ne
  obtain ⟨J, hJImpl⟩ : ∃ J, J = 16 * l * N := ⟨_, rfl⟩
  obtain ⟨U, d, hU⟩ := f₃ (k * (l * J)) (by rw [hJImpl]; positivity)
  obtain ⟨U', pu, fx⟩ := hk _ U (dvd_mul_right _ _) fun a m => ⟨(hU a m).1, (hU a m).2.2⟩
  have lv : ∀ a, J • a ∈ submoduleInProof_55 _ → ∀ i, π ((k * (l * J)) • φ i a) = 0 := fun a m i => by
    rw [mul_smul, map_nsmul, mul_smul, ← map_nsmul (φ i),
      show π (l • φ i _) = 0 from z.up _ m i, smul_zero]
  have ul : ∀ a ∈ submoduleInProof_55 _, U' a ∈ submoduleInProof_55 _ :=
    fun a m => by simpa using add_mem (fx a (nsmul_mem m 8)) m
  have mvPolynomialSubring := sumEqProd_7 t' (Finset.univ : Finset ι)
  have sg : ∀ a, J • a ∈ submoduleInProof_55 _ → ∀ a', J • a' ∈ submoduleInProof_55 _ →
    γ.1 (ε (explicitBounds_7 a a')) = ε (explicitBounds_7 (U' a) (U' a')) :=
    fun a m a' m' => by
      rw [← iso.sum, ← iso.sum (U' a), mvPolynomialSubring, mvPolynomialSubring, map_prod]
      exact Finset.prod_congr rfl fun i _ => by
        rw [pu, pu, (hU _ (lv a m i)).2.2 _ (lv a' m' i)]
  obtain ⟨V', hV⟩ := existsBasisFunProd_2 U'
  have m0 : 16 * l ≠ 0 := by positivity
  have := NeZero.mk m0
  have pderivGt : ∀ x, ∃ a ∈ submoduleInProof_55 n, explicitBounds_6 a = explicitBounds_2 x := fun x =>
    (xIdentity_11 (oneNeZeroInProof x)).imp fun a k =>
      ⟨submoduleIff_10.2 ⟨x, k⟩, k⟩
  have submoduleExpIdentity_5 : 16 * l ∣ J := hJImpl ▸ dvd_mul_right _ _
  obtain ⟨d', hd⟩ := mulIdentity_460 (σ := σ) (m := 16 * l) s s ⟨8 * l, by
    ring⟩ (r₂ _ X.minpolyIdentity.sg.isOpenUnivDifferentiableOnConst).1
    (r₂ F f₁).1 (by
      obtain ⟨β, k⟩ := algebraicClosureNeZero X.minpolyIdentity 0
      obtain ⟨a, ha⟩ := z.gEqInl fun _ => explicitBounds_9 β
      refine Function.ne_iff.2 ⟨explicitBounds_6 a, Finset.prod_ne_zero_iff.2 fun i _ => ?_⟩
      rw [r₁, ha, X.minpolyIdentity.polynomialMvPolynomial]
      intro o
      refine k ?_
      rw [algebraicClosureInProof_9, map_mul, mul_left_comm, zero_add, o, mul_zero])
    (fun x => by
      obtain ⟨a, m, q⟩ := pderivGt x
      rw [← q, ← explicitBoundsIdentity_13]
      refine (r₂ _ X.minpolyIdentity.sg.isOpenUnivDifferentiableOnConst).2 _ fun i => ?_
      obtain ⟨y, p⟩ := submoduleIff_10.1 (nsmul_mem (iso.den i a m) 8)
      rw [map_nsmul, show 16 * l = 2 * (8 * l) by
        ring, mul_smul, explicitBoundsIdentity_13, mul_smul, p]
      exact castOfNatSmulFstEq X.minpolyIdentity.sg y)
    (fun x => by
      obtain ⟨a, m, q⟩ := pderivGt x
      rw [← q, ← explicitBoundsIdentity_13]
      refine (r₂ F f₁).2 _ fun i => ?_
      rw [map_nsmul, mul_smul]
      exact f₂ _ (z.up a m i))
    V'.toLinearMap (((submoduleInProof_55 _).comap (nsmulAddMonoidHom J)).map
      addMonoidHomMk_5.toAddMonoidHom)
    (c := ∏ _i : ι, σ X.c * d)
    (fun x => by
      obtain ⟨a, m, q⟩ := pderivGt x
      obtain ⟨a, rfl⟩ := aIdentity_25 two_ne_zero a
      obtain ⟨y, p⟩ :=
        submoduleIff_10.1 (fx a (submoduleMembership_61 (by
          decide) m))
      refine ⟨y, ?_⟩
      rw [addIdentity_14, explicitBoundsEq, ← p, ← q, Int.cast_ofNat,
        ← Nat.cast_ofNat (R := ℝ), ← explicitBoundsIdentity_13,
        ← explicitBoundsIdentity_7, smul_sub, add_sub_cancel, ← map_nsmul]
      exact hV _)
    (fun x x' p => by
      obtain ⟨a, m, q⟩ := pderivGt x
      obtain ⟨a', m', q'⟩ := pderivGt x'
      obtain ⟨a, rfl⟩ := aIdentity_25 m0 a
      rw [← q, ← q', ← explicitBoundsIdentity_13] at p
      obtain rfl : U' a = a' := nsmul_right_injective m0
        ((map_nsmul U' _ _).symm.trans (injectiveInProof_47 ((hV _).symm.trans p)))
      obtain ⟨y, o⟩ :=
        submoduleIff_10.1 (aMemSubmodule_7
        (a := a) fun w n => by
        obtain ⟨j, hj⟩ := zIdentity_17 m' (ul w n)
        have u := congrArg (fun t => t * t) (sg a (submoduleMembership_61 submoduleExpIdentity_5 m) w
          (nsmul_mem n _))
        beta_reduce at u
        rw [← map_mul, ← t'.add, ← t'.add, hj, ← two_mul (j : ℚ), mulEqOne_47 t',
          map_eq_one_iff _
          γ.1.injective] at u
        obtain ⟨i, hi⟩ := rEqK_2 (r := (explicitBounds_7 a w : ℚ)) (by
          rw [← map_one e, ← u, minpolyIdentity.ex]
          push_cast
          rw [two_mul])
        exact ⟨i, by exact_mod_cast hi⟩)
      exact ⟨y, by rw [← q, explicitBoundsIdentity_13, o]⟩)
    (by
      rintro _ ⟨a, m, rfl⟩
      change σ (∏ i, expInProof_6 X.Ω (R i (explicitBounds_6 a))) = _ * ∏ i, F (R i (V' (explicitBounds_6 a)))
      rw [hV, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [r₁, r₁, X.minpolyIdentity.polynomialMvPolynomial, map_mul, hσ, (hU _ (lv a m i)).2.1, pu, mul_assoc])
    (by
      rintro _ ⟨a, m, rfl⟩ _ ⟨a', m', rfl⟩
      change σ (expInProof_3 (explicitBounds (explicitBounds_6 a) (explicitBounds_6 a'))) = expInProof_3
        (explicitBounds (V' (explicitBounds_6 a)) (V' (explicitBounds_6 a')))
      rw [hV, hV, dotProductEq_3, dotProductEq_3, Complex.ofReal_ratCast,
        Complex.ofReal_ratCast, ← minpolyIdentity.ex, ← minpolyIdentity.ex,
        hσ, sg a m a' m'])
    (fun x => (pderivGt x).imp fun a k => ⟨nsmul_mem k.1 J, k.2⟩)
    fun β => ⟨explicitBounds_9 β,
      submoduleMembership_61 submoduleExpIdentity_5 (submoduleMembership_13 m0 β),
      explicitBoundsIdentity_11 β⟩
  have key : ∀ a, J • a ∈ submoduleInProof_55 _ → σ c * e (γ.1 (θ a)) = d' * c * e (θ (U' a)) :=
    fun a m => by
    have : σ (expInProof_6 W (explicitBounds_6 a)) = d' * expInProof_6 W (V' (explicitBounds_6 a)) :=
      hd _ ⟨a, m, rfl⟩
    rwa [hV, minpolyIdentity.polynomialMvPolynomial, minpolyIdentity.polynomialMvPolynomial, map_mul, hσ, ← mul_assoc] at this
  have mvPolynomialInProof := key b (submoduleMembership_61 (Dvd.dvd.trans ⟨8 * l, by ring⟩ submoduleExpIdentity_5) b1Impl)
  obtain ⟨w, w1Impl, w2Impl, submoduleExpSym⟩ := addIdentity_126 t' two_ne_zero fx b1Impl
  rw [w2Impl, t'.mapsToIdentity b w w1Impl, submoduleExpSym, hEMembership_2, one_mul, map_one, map_one, mul_one, mul_one] at mvPolynomialInProof
  have up : ∀ {a : ExplicitBoundsCarrier n}, N • a ∈ submoduleInProof_55 _ → J • a ∈ submoduleInProof_55 _ :=
    submoduleMembership_61 (hJImpl ▸ dvd_mul_left _ _)
  refine ⟨U', ⟨ul, fun a m => ⟨e.injective (mul_left_cancel₀ ((_root_.map_ne_zero σ).2 c0) ?_),
    fun a' m' => sg a (up m) a' (up m')⟩⟩, fun a m i => (hU _ (lv a (up m) i)).1.trans
      (congrArg π (pu i a).symm)⟩
  rw [key a (up m), mvPolynomialInProof]

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end

section
open ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

variable {K M L : intermediateFieldAlgebraicClosure_2} [NumberField K] [NumberField M] [NumberField L] {A : IrredInlCondition K}
    {e : algebraicClosureInProof →+* ℂ}
  {ε : ℚ → algebraicClosureInProof} {g l : ℕ} {X : AddMonoidEndSubmoduleAltData M e ε (Fin g)}
    {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier (Fin g)}
omit [NumberField K] [NumberField M]

theorem KerSubmoduleIsOfFinAddOrderData.minpolyIdentityLinearMapGt (h : KerSubmoduleIsOfFinAddOrderData A X π) (analyticAtInProof : l ≠ 0)
    (k : ∀ a ∈ submoduleInProof_55 _, π (l • a) = 0) :
    MatrixIsoLowQuotientAddGroupData X π X.Ω (fun _ : Unit => .id) l :=
  ⟨h, X.minpolyIdentity.sg, ⟨fun _ => linearMapInProof_4, by simp, analyticAtInProof, fun _ _ q => nsmul_mem q _⟩,
    fun x => ⟨x (), fun _ => rfl⟩, fun _ q => h.ker.1 (q ()), fun a q _ => k a q⟩

theorem KerSubmoduleIsOfFinAddOrderData.submoduleConditionGt_2 (h : KerSubmoduleIsOfFinAddOrderData A X π) (analyticAtInProof : l ≠ 0)
    (k : ∀ a ∈ submoduleInProof_55 _, π (l • a) = 0) {γ : algebraicClosureInProof_2 K}
    (r : γ.1 (ε (1 / 8)) = ε (1 / 8)) (f : ∀ P : AlgebraMapCarrier A, (8 * l) • P = 0 → γ • P = P) :
    SubmoduleCondition_41 ε π (fun _ : Unit => .id) γ := by
  refine ⟨⟨fun P q => f P (by rw [mul_comm, mul_smul, q, smul_zero]), r⟩, 8 * l, by positivity,
    fun N U ⟨d, hd⟩ u => ⟨U, fun _ _ => rfl, fun a q => h.ker.1 ?_⟩⟩
  have : (8 * l) • π a = 0 := by rw [← map_nsmul, mul_comm, mul_smul, k _ q]
  rw [AddMonoidHom.mem_ker, map_sub, ← (u a (by
    rw [map_nsmul, hd, mul_comm, mul_smul, this, smul_zero])).1, f _ this, sub_self]

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end

section
open ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

variable {K M : intermediateFieldAlgebraicClosure_2} {A : IrredInlCondition K} {e : algebraicClosureInProof →+* ℂ} {ε : ℚ →
    algebraicClosureInProof} {g : ℕ} {X : AddMonoidEndSubmoduleAltData M e ε (Fin g)}
  {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n']

theorem existsSubmoduleFinSumFinEquiv {L : AddSubgroup (ExplicitBoundsCarrier n)} (h : L ≤ submoduleInProof_55 n) {m : ℕ}
    (m0 : m ≠ 0)
    (k : ∀ a ∈ submoduleInProof_55 n, m • a ∈ L) : ∃ T l, AddSubgroupLowSubmoduleMapNsmulData L T l ∧
      ∃ i, ∀ a, T.symm (toFunSingle (m := fun _ : Fin 8 => n) i a) ∈ submoduleInProof_55 _ → a ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := mulEqAdd_35 m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : ExplicitBoundsCarrier (ExplicitBoundsAbelianVarietyCarrier n) →ₗ[ℚ] Fin 4 → ExplicitBoundsCarrier n :=
    LinearMap.pi fun i => linearMapFunLeft (σ (.inl i))
  let q : ExplicitBoundsCarrier (ExplicitBoundsAbelianVarietyCarrier n) →ₗ[ℚ] Fin 4 → ExplicitBoundsCarrier n :=
    LinearMap.pi fun i => linearMapFunLeft (σ (.inr i))
  have all : ∀ {P : ExplicitBoundsCarrier n → Prop} {a : ExplicitBoundsCarrier (ExplicitBoundsAbelianVarietyCarrier n)}, (∀ i, P (p a i)) →
    (∀ i, P (q a i)) →
      ∀ i, P (linearMapFunLeft i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have injectiveIdentity : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨explicitBounds_34 fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, explicitBounds_7 a b = linearMapCompl (p a) (p b) + linearMapCompl (q a) (q b) :=
    fun a b => by
    rw [sumIdentity_74, ← σ.sum_comp, Fintype.sum_sum_type, linearMapIdentity_15,
      linearMapIdentity_15]
    rfl
  let r := q - linearMapProj_3 A ∘ₗ p
  let L' : AddSubgroup (ExplicitBoundsCarrier (ExplicitBoundsAbelianVarietyCarrier n)) :=
    { carrier := {a | (∀ i, p a i ∈ addSubgroupInProof_15 L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ addSubgroupInProof_15 L :=
    fun a p b q => zIdentity_21 (h p) (h q)
  have low : ∀ a, (∀ i, linearMapFunLeft i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (gMembership_16 A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • linearMapFunLeft i a ∈ submoduleInProof_55 n := fun a x =>
    all (P := fun y => m • y ∈ submoduleInProof_55 n) (fun i =>
      submoduleMembership_73 k (x.1 i)) fun i =>
        submoduleMembership_73 k (by
      have := add_mem (le (x.2 i)) (gMembership_16 A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : AddMonoidEndSubmoduleAltData_2 (M := ⊥) 1 m L' :=
    ⟨m0, fun a => (addMemAddSubgroup_2 h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := injectiveIdentity u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => submoduleIff_28.2 fun i => map_nsmul (linearMapFunLeft i) m a ▸ up a x i,
      fun g a a' x y => by
      have := submoduleIff_28.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i =>
        map_nsmul (linearMapFunLeft i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : intermediateFieldAlgebraicClosure_2) :=
    { to_finiteDimensional :=
      (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ algebraicClosureInProof)) }
  obtain ⟨T, t₁, t₂⟩ := st.submoduleIff_36
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (linearMapFunLeft i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    σ (.inr 0), fun a x => ?_⟩
  swap
  · have := ((t₂ _).2 x).2 0
    rw [T.apply_symm_apply] at this
    change linearMapFunLeft (n := fun _ : Fin 8 => n) _ _ - linearMapProj_3 A (p _) 0 ∈ L at this
    rwa [show p _ = 0 from funext fun i => (singleIdentity_44 _ _ _).trans
      (Pi.single_eq_of_ne (σ.injective.ne Sum.inl_ne_inr) _), map_zero, singleIdentity_44,
        Pi.single_eq_same,
      Pi.zero_apply, sub_zero] at this
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - linearMapProj_3 A _ i = y (_ - linearMapProj_3 A _ i)
  rw [map_sub, sumIdentity_207, sumIdentity_207, map_sum]
  simp only [map_zsmul]
  rfl

theorem submatrixInProof_3 (q : n ≃ n') (W : Matrix n' n' ℂ) :
    MatrixCondition_23 W (W.submatrix q q) (toFunMapAdd_3 q) :=
  ⟨(1 : Matrix n' n' ℂ).submatrix q (Equiv.refl _), fun a =>
    (submatrixIdentity_29 q W (explicitBounds_6 a)).trans (by
    rw [submatrix_mulVec_equiv, one_mulVec]; rfl)⟩

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end

end

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitBounds.BotLtDvdMulTheory

open Matrix Module IntermediateField

variable {K M L : intermediateFieldAlgebraicClosure_2} [NumberField K] [NumberField M] [NumberField L]

theorem yIdentity_2 {C : Type} [AddCommGroup C] (w : algebraicClosureInProof_2 K →* AddMonoid.End C)
    {N c : ℕ}
    (hf : {y : C | N • y = 0}.Finite) (hc : {y : C | N • y = 0}.ncard ≤ c)
    (ho : ∃ S : Finset algebraicClosureInProof, ∀ γ : algebraicClosureInProof_2 K, (∀ z ∈ S, γ.1 z = z) → ∀ y, N • y = 0 →
      w γ y = y) :
    ∃ (L : intermediateFieldAlgebraicClosure_2) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ c.factorial * finrank ℚ K ∧
      ∀ γ : algebraicClosureInProof_2 K, (∀ z ∈ L, γ.1 z = z) ↔ ∀ y, N • y = 0 → w γ y = y := by
  have : IsAlgClosure ℚ algebraicClosureInProof := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ algebraicClosureInProof := IsAlgClosure.isGalois ℚ algebraicClosureInProof
  obtain ⟨G, -, h2, h3, h4⟩ := IsAlgClosedValuationPrimesCondition.yIdentity_32 w hf hc
  have h1 : AlgebraicClosureCondition_3 G := ho.imp fun S k γ q => (h4 γ).2 (k γ q)
  have h5 : finrank ℚ (fixedField (G.map (algebraicClosureInProof_10 K))) = G.index * finrank ℚ K := by
    rw [finrank_eq_fixingSubgroup_index, fixedFieldEqAlgebraicClosure h1,
      Subgroup.index_map_of_injective _ (injectiveAlgebraicClosure_2 K),
        algebraicClosureEqFixingSubgroup, ← finrank_eq_fixingSubgroup_index]
  refine ⟨fixedField (G.map (algebraicClosureInProof_10 K)),
    @NumberField.mk _ _ inferInstance (.of_finrank_pos
    (h5 ▸ Nat.mul_pos h2.bot_lt finrank_pos)), fun z hz => (mem_fixedField_iff _ _).2 ?_,
    h5 ▸ Nat.mul_le_mul_right _ h3, fun γ => Iff.trans ?_ (h4 γ)⟩
  · rintro _ ⟨g, -, rfl⟩
    exact g.2 z hz
  refine (IntermediateField.mem_fixingSubgroup_iff _ (algebraicClosureInProof_10 K γ)).symm.trans ?_
  rw [fixedFieldEqAlgebraicClosure h1,
    Subgroup.mem_map_iff_mem (injectiveAlgebraicClosure_2 K)]

theorem zIdentity_5 {ζ : algebraicClosureInProof} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1) :
    ∃ (L : intermediateFieldAlgebraicClosure_2) (_ : NumberField L), K ≤ L ∧ ζ ∈ L ∧ finrank ℚ L ≤ finrank ℚ K * N ∧
      ∀ γ : algebraicClosureInProof_2 K, γ.1 ζ = ζ → ∀ z ∈ L, γ.1 z = z := by
  have hi : IsIntegral ℚ ζ := .of_pow hN.bot_lt (hζ ▸ isIntegral_one)
  have := adjoin.finiteDimensional hi
  refine ⟨K ⊔ ℚ⟮ζ⟯, {}, le_sup_left, (le_sup_right : ℚ⟮ζ⟯ ≤ _) (mem_adjoin_simple_self ℚ ζ),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ?_), fun γ h z hz => ?_⟩
  · rw [adjoin.finrank hi]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ ζ (Polynomial.monic_X_pow_sub_C 1 hN)
      (by simp [hζ]))).trans Polynomial.natDegree_X_pow_sub_C.le
  have : K ⊔ ℚ⟮ζ⟯ ≤ ((γ.1 : algebraicClosureInProof →+* algebraicClosureInProof).eqLocusField
    (RingHom.id algebraicClosureInProof)).toIntermediateField
      fun q => SubfieldClass.ratCast_mem _ q := sup_le γ.2 (adjoin_simple_le_iff.2 h)
  exact this hz

variable {A : IrredInlCondition K} {e : algebraicClosureInProof →+* ℂ} {ε : ℚ →
    algebraicClosureInProof} {g l : ℕ} {X : AddMonoidEndSubmoduleAltData M e ε (Fin g)}
  {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A} {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι]
    {W : Matrix n n ℂ}
  {φ : ι → ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier (Fin g)}

theorem existsPrimeRestrict (z : IsAlgClosedValuationPrimesCondition.MatrixIsoLowQuotientAddGroupData X π W φ l) (le : K ≤ L)
    (f : ∀ γ : algebraicClosureInProof_2 L, IsAlgClosedValuationPrimesCondition.SubmoduleCondition_41 ε π φ (GroundNumberFieldCondition.restrictImpl le γ)) :
    ∃ Y : AddMonoidEndSubmoduleAltData L e ε n, Y.Ω = W ∧ ∀ (γ : algebraicClosureInProof_2 L) (p : ℕ), p.Prime →
      (∀ (N : ℕ) (P : AlgebraMapCarrier A), ¬ p ∣ N → N • P = 0 → GroundNumberFieldCondition.restrictImpl le γ • P = P) → ∀ N,
        ¬ p ∣ N → ExplicitBoundsCondition_5 Y.Φ γ N := by
  classical
  obtain ⟨c, θ, minpolyIdentity, law⟩ := z.existsSubmoduleConditionSubmodule
  let w : algebraicClosureInProof_2 L →* AddMonoid.End (AlgebraMapCarrier A) :=
    (DistribMulAction.toAddMonoidEnd (algebraicClosureInProof_2 K) (AlgebraMapCarrier A)).comp (GroundNumberFieldCondition.restrictImpl le)
  let ρ : ι → ExplicitBoundsCarrier n →+ AlgebraMapCarrier A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, inlInr_2, hN⟩ := mNeSubmodule a
    obtain ⟨U, -, u⟩ := law _ (f γ) N inlInr_2
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ submoduleInProof_55 n := z.low
  have up : ∀ a ∈ submoduleInProof_55 n, ∀ i, l • ρ i a = 0 :=
    fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := IsAlgClosedValuationPrimesCondition.existsAddMonoidEnd_2 w ρ (submoduleInProof_55 n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, natDegreeBound⟩ := coprimeDvdPow (r := 2) l z.iso.ne
  have fx : ∀ γ : algebraicClosureInProof_2 L, (∀ (j : ℕ) (P : AlgebraMapCarrier A), 2 ^ j • P = 0 →
    GroundNumberFieldCondition.restrictImpl le γ • P = P) →
      ∀ j, ExplicitBoundsCondition_5 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (IsAlgClosedValuationPrimesCondition.xEqZero_16 (j := j) hd ?_ (by
      rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := natDegreeBound
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have avImpl : AlgebraicClosureAddMonoidEndConstr ε θ Φ := by
    refine leftNeZeroOfMulInjective_2 minpolyIdentity ⟨fun γ N inlInr_2 => ?_, fun N inlInr_2 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N inlInr_2
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : FactorialCarrier n N × ι =>
        pIdentity_7 (ρ x.2 (explicitBounds_9 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := subMemSubmodule_3 inlInr_2 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (GroundNumberFieldCondition.restrictImpl le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.factorialBoundIdentity.pIdentity_20.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, avImpl, minpolyIdentity⟩, rfl, fun γ p pp u N nd y hy => ?_⟩
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : ExplicitBoundsCarrier n ⧸ submoduleInProof_55 n) = x • (p ^ s • a : ExplicitBoundsCarrier n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end ExplicitBounds.BotLtDvdMulTheory

end
