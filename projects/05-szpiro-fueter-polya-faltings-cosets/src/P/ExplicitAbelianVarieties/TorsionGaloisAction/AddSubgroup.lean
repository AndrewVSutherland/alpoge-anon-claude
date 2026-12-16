import Mathlib.Data.Matrix.ColumnRowPartitioned
import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.Isomorphic
import P.ExplicitAbelianVarieties.TorsionGaloisAction.ValuationIffNorm
import P.ExplicitAbelianVarieties.TorsionGaloisAction.Surjective
import P.ExplicitAbelianVarieties.TorsionGaloisAction.ExplicitBoundsCondition
import P.ExplicitAbelianVarieties.TorsionGaloisAction.ExistsComputableExp

section

section
open ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.TorusAlgebraization
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

open MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {e : algebraicClosureInProof →+* ℂ}
  {ι : Type} [Fintype ι] {Λ : AddSubgroup E} {f : E → ι → ℂ} {K : intermediateFieldAlgebraicClosure_2}

theorem existsZeroSmulEval_2 (h : SiegelAlgebraMapCondition e Λ f) {g : RingAut algebraicClosureInProof}
    {σ : RingAut ℂ} (hσ : ∀ x, σ (e x) = e (g x))
    (h₁ : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ w, ExplicitBoundsCondition_8 f σ z w)
    (h₂ : ∀ w w' (n : ℕ), n ≠ 0 → n • w ∈ Λ → n • w' ∈ Λ →
      ∃ z z', ExplicitBoundsCondition_8 f σ z w ∧ ExplicitBoundsCondition_8 f σ z' w' ∧
        ExplicitBoundsCondition_8 f σ (z + z') (w + w')) :
    ∃ φ : E ⧸ Λ →+ E ⧸ Λ, ExplicitBoundsCondition_6 f σ φ := by
  have ex : ∀ z, ∃ w, ExplicitBoundsCondition_8 f σ z w :=
    fun z => h.yIdentity_30 (fun n =>
    cNeZero_3 h (σ := σ) (z := z) (c := 0)
    (y := 0) (n.trans (zero_smul _ _).symm) rfl) fun p d hp k => by
      have cjImpl : ∀ y : ι → ℂ, eval₂ e (fun s => σ (y s)) p =
          σ (eval₂ (e.comp g.symm.toRingHom) y p) := fun y => by
        refine Eq.trans ?_ (eval₂_comp_left σ.toRingHom _ y p).symm
        congr 1
        exact RingHom.ext fun x => ((hσ _).trans (congrArg e (g.apply_symm_apply x))).symm
      have := Continuous.ext_on h.denseDistinct_2 (continuousGtEval
        (e.comp g.symm.toRingHom) (g := f)
        (fun s => (continuous_apply s).comp h.diff.continuous) p) (continuous_const (y := 0)) (by
          rintro z ⟨n, n0, hn⟩
          obtain ⟨w, c, hc⟩ := h₁ z n n0 hn
          refine σ.injective ?_
          rw [← cjImpl, hc, evalIdentity_96 e hp, k, mul_zero, map_zero])
      rw [cjImpl, congrFun this z, map_zero]
  have two : ∀ {z w : Fin 2 → E}, ExplicitBoundsCondition_8 f σ (z 0) (w 0) →
    ExplicitBoundsCondition_8 f σ (z 1) (w 1) →
      ExplicitBoundsCondition_8 (fun (z : Fin 2 → E) (x : Fin 2 → ι) => ∏ j, f (z j) (x j)) σ z w := by
    rintro z w ⟨c, a⟩ ⟨c', b⟩
    refine ⟨c * c', funext fun x => ?_⟩
    simp only [Fin.prod_univ_two, map_mul, congrFun a, congrFun b, Pi.smul_apply, smul_eq_mul]
    ring
  refine existsAddMonoidHomMk_3 h ex (fun z w z' w' a b => ?_) fun _ _ => id
  obtain ⟨v, hvImpl⟩ := ex (z + z')
  let T : (Fin 2 → E) →L[ℂ] Fin 2 → E := .pi ![.proj 0 + .proj 1, .proj 1]
  have k := continuousLinearMapProj_6 (h.pow 2) (T := T) (fun z m => Fin.forall_fin_two.2
    ⟨fun _ => Λ.add_mem (m 0 trivial) (m 1 trivial), fun _ => m 1 trivial⟩) hσ (fun w n n0 m => by
      obtain ⟨z, z', a, b, c⟩ := h₂ (w 0) (w 1) n n0 (m 0 trivial) (m 1 trivial)
      exact ⟨![z, z'], two a b, two c b⟩) (two (z := ![z, z']) (w := ![w, w']) a b)
  exact (subIff_30 h hvImpl).2
    ((subIff_30 (h.pow 2) (two (z := T ![z, z']) (w := ![v, w']) hvImpl b)).1 k 0
      trivial)

theorem rangeIdentity_299 (h : SiegelAlgebraMapCondition e Λ f) {Q : Type} [AddCommGroup Q]
    {L : AddSubgroup Q} (r : Q →+ E)
    (ker : ∀ a, r a ∈ Λ ↔ a ∈ L) (gEqInl : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ a, r a = z)
    (den : ∀ a, ∃ n : ℕ, n ≠ 0 ∧ n • a ∈ L) (Φ : algebraicClosureInProof_2 K →* AddMonoid.End (Q ⧸ L))
    (co : ∀ (g : algebraicClosureInProof_2 K) (σ : RingAut ℂ), (∀ x, σ (e x) = e (g.1 x)) → ∀ a a' : Q, Φ g a = a' →
      ExplicitBoundsCondition_8 f σ (r a) (r a')) :
    ∃ (A : IrredInlCondition K) (c u : _) (π : Q ⧸ L →+ AlgebraMapCarrier A), AlgebraicClosureAddSubgroupAlgebra e A c Λ f u ∧
      (∀ a : Q, AdditiveOverSpecCarrier_2.toFunAdditive A e rfl (π a) = u (r a)) ∧ Function.Injective π ∧
      (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧ ∀ g y, π (Φ g y) = g • π y := by
  obtain ⟨A, c, u, k⟩ := h.existsAlgebraMapAlgebraicNumbers K fun σ s => by
    obtain ⟨g₀, h₀⟩ := existsRingAutAlgebraicClosure e (σ.toRingHom.comp e)
    obtain ⟨g, hg⟩ : ∃ g : algebraicClosureInProof_2 K, ∀ x, σ (e x) = e (g.1 x) :=
      ⟨⟨g₀, fun x hx => e.injective ((h₀ x).trans (s x hx))⟩, fun x => (h₀ x).symm⟩
    refine existsZeroSmulEval_2 h hg (fun z n n0 m => ?_) fun w w' n n0 m m' => ?_
    · obtain ⟨a, rfl⟩ := gEqInl z n n0 m
      obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
      exact ⟨_, co g σ hg a a' q.symm⟩
    · have : ∀ a' : Q, ∃ a : Q, Φ g a = a' := fun a' => by
        obtain ⟨a, q⟩ := QuotientAddGroup.mk_surjective (Φ g⁻¹ a')
        refine ⟨a, ?_⟩
        rw [q]
        change (Φ g * Φ g⁻¹) _ = _
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      obtain ⟨a', rfl⟩ := gEqInl w n n0 m
      obtain ⟨b', rfl⟩ := gEqInl w' n n0 m'
      obtain ⟨a, p⟩ := this a'
      obtain ⟨b, q⟩ := this b'
      refine ⟨_, _, co g σ hg a a' p, co g σ hg b b' q, ?_⟩
      rw [← map_add, ← map_add]
      exact co g σ hg _ _ ((map_add (Φ g) _ _).trans (congrArg₂ (· + ·) p q))
  have u0 : ∀ a, u (r a) = 0 ↔ a ∈ L := fun a => by rw [← ker, ← k.ker, AddMonoidHom.mem_ker]
  choose j hj using fun a : Q => (k.algebraicClosureIdentity_2 (r a)).2 (by
    obtain ⟨n, n0, m⟩ := den a
    exact h.alg _ n n0 (map_nsmul r n a ▸ (ker _).2 m))
  let j' : Q →+ AlgebraMapCarrier A := .mk' j fun a b => injectiveGt_4 A e (by
    beta_reduce
    rw [map_add, hj, hj, hj, map_add, map_add])
  have j0Impl : ∀ a, j' a = 0 ↔ a ∈ L := fun a => by
    rw [← u0, ← hj, ← (injectiveGt_4 A e).eq_iff, map_zero]
    rfl
  refine ⟨A, c, u, QuotientAddGroup.lift L j' fun a m => (j0Impl a).2 m, k, hj,
    (injective_iff_map_eq_zero _).2 fun y q => ?_, fun P t => ?_, fun g y =>
      injectiveGt_4 A e ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact (QuotientAddGroup.eq_zero_iff a).2 ((j0Impl a).1 q)
  · obtain ⟨n, n0, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 t
    obtain ⟨z, q⟩ := k.surj (AdditiveOverSpecCarrier_2.toFunAdditive A e rfl P)
    obtain ⟨a, rfl⟩ := gEqInl z n n0.ne' (by
      rw [← k.ker, AddMonoidHom.mem_ker, map_nsmul, q, ← map_nsmul, hn, map_zero])
    exact ⟨a, injectiveGt_4 A e ((hj a).trans q)⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (Φ g a)
    obtain ⟨σ, s⟩ := existsRingAut_4 e g.1
    rw [← q]
    exact (hj a').trans ((k.iffSpecIdentityCategory s (hj a) _).2 (co g σ s a a' q.symm)).symm

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

section
open ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.TorusAlgebraization ExplicitBounds.ThetaFunctions
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

open Matrix
variable {g : ℕ} {e : algebraicClosureInProof →+* ℂ} {ε : ℚ → algebraicClosureInProof} {L : intermediateFieldAlgebraicClosure_2}
    {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : ExplicitBoundsCarrier (Fin g) → algebraicClosureInProof} {Φ : CompletionCondition.addMonoidEndInProof_8 L (Fin g)}

noncomputable def addSubgroupInProof_20 (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  (AddMonoidHom.mk' (fun l => explicitBounds_3 Ω (explicitBounds_2 l)) fun l l' => by
    rw [addIdentity_14, addIdentity_79]).range

theorem subalgebraOpensEqMul (h : AlgebraicClosureMatrixExpConstrData e Ω c ε θ) (a : ExplicitBoundsCarrier (Fin g))
    (b : FactorialCarrier (Fin g) 4) :
    subalgebraOpens_2 4 Ω (explicitBounds_6 a) b = c * e (explicitBounds_24 4 ε θ a b) := by
  rw [← expEqSubalgebraOpens, explicitBounds_24, explicitBounds_24, map_mul, h.ex, h.polynomialMvPolynomial, mul_left_comm]

theorem tDistinct_2 (h : AlgebraicClosureMatrixExpConstrData e Ω c ε θ)
    (a : ExplicitBoundsCarrier (Fin g)) : ∃ t : ℂ, t ≠ 0 ∧
    expInProof_24 4 Ω (explicitBounds_3 Ω (explicitBounds_6 a)) = t • fun b =>
      e (explicitBounds_24 4 ε θ a b) := by
  have k := h.sg.subalgebraOpensEqExp 4 (explicitBounds_6 a)
  refine ⟨_, mul_ne_zero (inv_ne_zero (expNeZero _)) fun z : c = 0 =>
    h.sg.subalgebraOpensNeZero (m := 4) (by decide)
    four_ne_zero (explicitBounds_6 a) (funext fun b => by
      rw [subalgebraOpensEqMul h, z, zero_mul, Pi.zero_apply]),
    ((eq_inv_smul_iff₀ (expNeZero _)).2 k.symm).trans (Eq.trans (congrArg _ ?_)
      (mul_smul _ _ _).symm)⟩
  exact funext (subalgebraOpensEqMul h a)

theorem zIdentity_52 (h : IsSymmPosDefCondition Ω) (z : Fin g →
    ℂ) (n : ℕ) (n0 : n ≠ 0) (m : n • z ∈ addSubgroupInProof_20 Ω) :
    ∃ a, explicitBounds_3 Ω (explicitBounds_6 a) = z := by
  obtain ⟨P, hP⟩ := h.existsToFunMapAdd
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨l, hl⟩ := m
  obtain ⟨a, rfl⟩ := xIdentity_11 (x := a) ⟨n, l, n0, P.injective (by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← hl, hP]
    rfl)⟩
  exact ⟨a, by rw [hP]⟩

theorem addSubgroupInProof_47 (h : AlgebraicClosureMatrixExpConstrData e Ω c ε θ) :
    SiegelAlgebraMapCondition e (addSubgroupInProof_20 Ω) (expInProof_24 4 Ω) := by
  obtain ⟨P, hP⟩ := h.sg.existsToFunMapAdd
  obtain ⟨Λ, m, k⟩ := addSubgroupIff_6 h.sg
  obtain rfl : Λ = addSubgroupInProof_20 Ω := AddSubgroup.ext fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, m]
    constructor
    · intro t
      rw [← hP]
      refine (AddSubgroup.closure_le ((addSubgroupInProof_20 Ω).comap (P : FinInProof (Fin g) →+ _))).2 ?_ t
      rintro _ ⟨l, rfl⟩
      exact ⟨l, (congrFun hP _).symm⟩
    · rintro ⟨l, t⟩
      exact AddSubgroup.subset_closure ⟨l, P.injective (hP ▸ t)⟩
  refine ⟨k.diff, k.ne, k.inj, k.imm, k.existsValuationSubringAlgebraMap, fun z n n0 m => ?_⟩
  obtain ⟨a, rfl⟩ := zIdentity_52 h.sg z n n0 m
  obtain ⟨t, -, ht⟩ := tDistinct_2 h a
  exact ⟨t, _, ht⟩

theorem rangeIdentity_98 (h : AlgebraicClosureMatrixExpConstrData e Ω c ε θ)
    (co : CompletionCondition.AlgebraicClosureCondition_4 ε θ Φ) :
    ∃ (A : IrredInlCondition L) (d u : _) (π : ExplicitBoundsCarrier (Fin g) ⧸ submoduleInProof_55
      (Fin g) →+ AlgebraMapCarrier A),
      AlgebraicClosureAddSubgroupAlgebra e A d (addSubgroupInProof_20 Ω) (expInProof_24 4 Ω) u ∧
        (∀ a : ExplicitBoundsCarrier (Fin g),
        AdditiveOverSpecCarrier_2.toFunAdditive A e rfl (π a) = u (explicitBounds_3 Ω (explicitBounds_6 a))) ∧
      Function.Injective π ∧ (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧
      ∀ τ y, π (Φ τ y) = τ • π y := by
  obtain ⟨P, hP⟩ := h.sg.existsToFunMapAdd
  refine rangeIdentity_299 (addSubgroupInProof_47 h) (.mk' (fun a =>
    explicitBounds_3 Ω (explicitBounds_6 a)) fun a b => by
    rw [← addIdentity_79]
    refine congrArg (explicitBounds_3 Ω) ?_
    ext <;> simp [explicitBounds_6]) (fun a =>
      ?_) (zIdentity_52 h.sg) mNeSubmodule Φ fun τ σ s
        a a' q => ?_
  · refine (exists_congr fun l => ?_).trans submoduleIff_10.symm
    change explicitBounds_3 Ω _ = explicitBounds_3 Ω _ ↔ _
    rw [← hP, P.injective.eq_iff, eq_comm]
  · obtain ⟨x, -, hx⟩ := co τ a a' q
    obtain ⟨t, -, ht⟩ := tDistinct_2 h a
    obtain ⟨t', t0, ht'⟩ := tDistinct_2 h a'
    refine ⟨σ t * e x / t', funext fun b => ?_⟩
    change σ (expInProof_24 4 Ω (explicitBounds_3 Ω (explicitBounds_6 a)) b) = _ *
      expInProof_24 4 Ω (explicitBounds_3 Ω (explicitBounds_6 a')) b
    simp only [ht, ht', Pi.smul_apply, smul_eq_mul, map_mul, s, congrFun hx b]
    field_simp

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end

section

section
open ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

variable {K M L : intermediateFieldAlgebraicClosure_2} [NumberField K] [NumberField M] [NumberField L] {A : IrredInlCondition K}
    {e : algebraicClosureInProof →+* ℂ}
  {ε : ℚ → algebraicClosureInProof} {g l : ℕ} {X : AddMonoidEndSubmoduleAltData M e ε (Fin g)}
    {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier (Fin g)}

open CategoryTheory AlgebraicGeometry in
theorem existsNumberField_5 {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : FinInProof (Fin g) →+ algebraMapAlgebraicClosure A e} (t : MatrixDimKerPullbackData A Ω j)
    (hε : ∀ t, e (ε t) = expInProof_3 t) :
      ∃ (M : intermediateFieldAlgebraicClosure_2) (_ : NumberField M) (X : AddMonoidEndSubmoduleAltData M e ε (Fin g)) (π : _),
      KerSubmoduleIsOfFinAddOrderData A X π ∧ X.Ω = Ω ∧ ∀ a,
        AdditiveOverSpecCarrier_2.toFunAdditive A e rfl (π a) = j (explicitBounds_6 a) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := AdditiveOverSpecCarrier_2.toFunAdditive A (i := algebraMap K algebraicClosureInProof) e rfl
  have inj : Function.Injective io := injectiveInProof_10 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : algebraMapAlgebraicClosure A e} (q : n • y = 0) : ∃ P, io P = y :=
    pIdentity_6
      (isAlgebraicAlgebraicClosure explicitBoundsAbelianVariety) rfl z q
  have tor : ∀ {n} {a : ExplicitBoundsCarrier (Fin g)}, n • a ∈ submoduleInProof_55 _ →
    (m * n) • j (explicitBounds_6 a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (addSubgroupIffSubmodule_3.2 ha)
  choose π₀ hπ using fun a : ExplicitBoundsCarrier (Fin g) => show ∃ y, io y = j (addMonoidHomMk_2 g a) by
    obtain ⟨n, n0, hn⟩ := mNeSubmodule a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A :=
    AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (explicitBounds_6 a) := hπ
  have fx (σ : subgroupRingAut_3 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : subgroupRingAut_3 (e '' K) →* Module.End ℤ (algebraMapAlgebraicClosure A e) :=
    { toFun σ := (explicitBoundsAbelianVariety_2 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => AdditiveOverSpecCarrier_2.ext (by
        change specInProof_4 (RingHom.id ℂ) ≫ P.specInProof_2 = _
        simp [specInProof_4])
      map_mul' σ τ := LinearMap.ext fun P => AdditiveOverSpecCarrier_2.ext (by
        change specInProof_4 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.specInProof_2 =
          specInProof_4 (σ.1 : ℂ →+* ℂ) ≫ specInProof_4 (τ.1 : ℂ →+* ℂ) ≫ P.specInProof_2
        simp [specInProof_4]) }
  have existsCastSubmatrix (σ : subgroupRingAut_3 (e '' K)) (ν : algebraicClosureInProof_2 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := AdditiveOverSpecCarrier_2.ext (by
    change specInProof_4 (σ.1 : ℂ →+* ℂ) ≫ specInProof_4 e ≫ _ =
      specInProof_4 e ≫ specInProof_4 (ν.1 : algebraicClosureInProof →+* algebraicClosureInProof) ≫ _
    rw [← Category.assoc, ← Category.assoc, specIdentity_4, specIdentity_4]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, minpolyIdentity, lc, hΦ⟩ :=
    PermEquivPermPhaseData.MatrixEndKerQuotientAddGroupData.algebraicClosureDistinct (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := pIdentity_7 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := existsAlgebraicClosure e (fx σ)
      rw [existsCastSubmatrix σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.impMono_2 (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((minpolyIdentity.ex r).trans (hε r).symm)
  have overSpec (γ : algebraicClosureInProof_2 M) (σ : algebraicClosureInProof_2 K) (q : σ.1 = γ.1) (a a' : ExplicitBoundsCarrier (Fin g))
    (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := existsRingAut_3 e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, existsCastSubmatrix _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := Affine.pointsGtDepGt K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, PermEquivPermPhaseData.injectiveRingHom_4 minpolyIdentity c0 lc
    ⟨max m' (max m 2), ?_⟩, minpolyIdentity⟩, π, ⟨le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, overSpec, j, t, hπ⟩, rfl, hπ⟩
  · rintro γ ⟨l, _, ι, l1, l2Impl⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine overSpec γ (restrictImpl le γ) rfl a a (AdditiveOverSpecCarrier_2.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ l2Impl (π a).overSpec_3 ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg AdditiveOverSpecCarrier_2.overSpec_3 (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact addSubgroupIffSubmodule_4.1
      (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, inlInr_2, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.surjective (io y)
    obtain ⟨a, rfl⟩ := xIdentity_52 inlInr_2.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

theorem inlEqFromCols_2 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : Fin g ⊕ Fin g → ℤ) :
    explicitBounds_3 Ω (explicitBounds_2 (a ∘ Sum.inl, a ∘ Sum.inr)) = fromCols Ω 1 *ᵥ fun j =>
      (a j : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, explicitBounds_3]
  congr 2 <;> exact funext fun i => Complex.ofReal_intCast _

theorem inlInrDet_2 {σ : K →+* ℂ} {U} {t : Fin g →
    _} {u : _ →+ AdditiveOverSpecCarrier_2 A σ} {Ω N : Matrix (Fin g) (Fin g) ℂ}
    {m : ℕ} (d : topologicalKrullDimUnbotD_3 A = g) (x : AbelianVarietyToOverOpensToOverData (U := U) t u) (s : IsSymmPosDefCondition Ω)
      (inlInr_2 : N.det ≠ 0) (m0 : m ≠ 0)
    (k : ∀ z, u (N *ᵥ z) = 0 → ∃ a : _ ⊕ Fin g → ℤ, z = fromCols Ω 1 *ᵥ fun j => (a j : ℂ))
    (k' : ∀ a : _ ⊕ Fin g → ℤ, m • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (a j : ℂ)) = 0) :
    ∃ (e ε : _) (M : intermediateFieldAlgebraicClosure_2) (_ : NumberField M) (X : AddMonoidEndSubmoduleAltData M e ε (Fin g)) (π : _),
      KerSubmoduleIsOfFinAddOrderData A X π ∧ X.Ω = Ω ∧
      e.comp (algebraMap K algebraicClosureInProof) = σ ∧ ∀ a ∈ submoduleInProof_55 _, π (m • a) = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e : algebraicClosureInProof →+* ℂ, e.comp (algebraMap K algebraicClosureInProof) = σ := by
    have : Algebra.IsAlgebraic ℚ algebraicClosureInProof := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K algebraicClosureInProof := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let _ := σ.toAlgebra
    exact ⟨(IsAlgClosed.lift : algebraicClosureInProof →ₐ[K] ℂ).toRingHom,
      RingHom.ext (IsAlgClosed.lift : algebraicClosureInProof →ₐ[K] ℂ).commutes⟩
  choose ε hε using fun t : ℚ => affineMembership e (x := expInProof_3 t)
    (let _ := e.toAlgebra; (isAlgebraicExp t).tower_top algebraicClosureInProof)
  obtain ⟨P, hP⟩ := s.existsToFunMapAdd
  let j : FinInProof (Fin g) →+ algebraMapAlgebraicClosure A e :=
    (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj : ∀ a, j a = u (N *ᵥ explicitBounds_3 Ω a) := fun a => by rw [← hP]; rfl
  have k₂ : ∀ l ∈ addSubgroupInProof_14 g, j (m • l) = 0 := fun l hl => by
    obtain ⟨a, rfl⟩ := addSubgroupIff_4.1 hl
    rw [map_nsmul, hj, ← k' (Sum.elim a.1 a.2), ← inlEqFromCols_2]
    rfl
  obtain ⟨M, i, X, π, b, c, h⟩ := existsNumberField_5 (j := j) ⟨d, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := k _ ((hj a).symm.trans z)
    rw [← inlEqFromCols_2, ← hP] at q
    exact P.injective q ▸ AddSubgroup.subset_closure ⟨_, rfl⟩, m, m0, k₂⟩, U, t, u, N, x, inlInr_2, hj⟩ hε
  refine ⟨e, ε, M, i, X, π, b, c, rfl, fun a z => injectiveInProof_10 A e rfl ?_⟩
  rw [map_zero, map_nsmul, map_nsmul, h, ← map_nsmul, k₂ _ (addSubgroupIffSubmodule_4.2 z)]

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end

section
open ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

variable {K M : intermediateFieldAlgebraicClosure_2} {A B C : IrredInlCondition K} {e : algebraicClosureInProof →+* ℂ} {ε : ℚ →
    algebraicClosureInProof} {g : ℕ} {X : AddMonoidEndSubmoduleAltData M e ε (Fin g)}
  {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A}

theorem zIdentity_66 [NumberField K] (Y : Finset algebraicClosureInProof) :
    ∃ m, ∀ g : algebraicClosureInProof_2 K, PrimeAlgebraicClosureCondition m g.1 → ∀ z ∈ Y, g.1 z = z := by
  have f := placeNotMem (N := (subgroupRingAut_3 (Y : Set algebraicClosureInProof)).comap
    (algebraicClosureInProof_2 K).subtype) ⟨Y, fun _ a => a⟩
  let E₀ := fun w : PlaceImpl K => (isMaximalIdeal_2 w).some
  refine ⟨f.toFinset.sup fun w => (E₀ w).p, fun g ⟨p, hp, e, lt, i⟩ => by_contra fun c => ?_⟩
  let E : SubalgebraValuationCondition (PlaceImpl.heightOneSpectrum_5 (e.comp (algebraMap K algebraicClosureInProof))) :=
    ⟨p, e, fun _ => Iff.rfl⟩
  have a := Finset.le_sup (f := fun w => (E₀ w).p) (f.mem_toFinset.2 ⟨g, ⟨E, i⟩, c⟩)
  have b := ((E₀ _).iffAboveAlgebraicClosure _).1 ((E.iffAboveAlgebraicClosure p).2 dvd_rfl)
  rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq (E₀ _).prime.out hp.out] at b
  exact (b ▸ a).not_gt lt

theorem KerSubmoduleIsOfFinAddOrderData.cNeNull (h : KerSubmoduleIsOfFinAddOrderData A X π) (σ : algebraicClosureInProof_2 K) (a) :
    ∃ a', σ • π a = π a' := by
  obtain ⟨n, n0, k⟩ := nDistinct_2 h a
  obtain ⟨a', e⟩ := h.gEqInl (σ • π a) (isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨n, Nat.pos_of_ne_zero n0, by rw [← smul_comm, k, smul_zero]⟩)
  exact ⟨a', e.symm⟩

theorem KerSubmoduleIsOfFinAddOrderData.pIdentity_68 (h : KerSubmoduleIsOfFinAddOrderData A X π) {j : ℕ}
    {P : AlgebraMapCarrier A} (p : 2 ^ j • P = 0) : ∃ a, π a = P :=
  h.gEqInl P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, p⟩)

theorem KerSubmoduleIsOfFinAddOrderData.pIdentity_20 [NumberField K] [NumberField M]
    (h : KerSubmoduleIsOfFinAddOrderData A X π) : ∃ m, ∀ σ : algebraicClosureInProof_2 K, PrimeAlgebraicClosureCondition m σ.1 →
    ∀ (j : ℕ) (P : AlgebraMapCarrier A), 2 ^ j • P = 0 → σ • P = P := by
  obtain ⟨S, hS⟩ := gMemAlgebraicClosure M
  obtain ⟨m₁, h₁⟩ := zIdentity_66 (K := K) S
  obtain ⟨m₂, h₂⟩ := X.avImpl.existsMvPolynomialTotalDegree
  obtain ⟨n, n0, hn⟩ := h.ker.2
  obtain ⟨k, c, hc, d⟩ := coprimeDvdPow (r := 2) n n0
  refine ⟨max m₁ m₂, fun σ i j P p => ?_⟩
  obtain ⟨a, rfl⟩ := h.pIdentity_68 p
  let D : AlgebraMapCarrier A →+ AlgebraMapCarrier A := DistribSMul.toAddMonoidHom _ σ - AddMonoidHom.id _
  have hD : ∀ P, D P = σ • P - P := fun _ => rfl
  rw [← sub_eq_zero, ← hD]
  refine valueEqZero_723 π D hc d (aIdentity_25 (by
    positivity)) (fun j a p => ?_) j a p
  obtain ⟨a', e⟩ := h.cNeNull σ a
  obtain ⟨γ, hγ⟩ : ∃ γ : algebraicClosureInProof_2 M, σ.1 = γ.1 :=
    ⟨⟨σ.1, hS _ (h₁ σ (GroundNumberFieldCondition.transLt_2 i (le_max_left ..)))⟩, rfl⟩
  have u := h.overSpec γ σ hγ a a' e
  rw [h₂ γ (hγ ▸ GroundNumberFieldCondition.transLt_2 i (le_max_right ..)) j _ (by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact h.ker.1 ((map_nsmul π _ _).trans p))] at u
  rw [hD, e, ← map_sub, ← map_nsmul]
  exact hn _ (QuotientAddGroup.eq_iff_sub_mem.1 u.symm)

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end

section
open ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

variable {K F M M' : intermediateFieldAlgebraicClosure_2} {A : IrredInlCondition K} {B : IrredInlCondition F} {e : algebraicClosureInProof →+* ℂ} {ε : ℚ →
    algebraicClosureInProof} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : FinInProof (Fin g) →+ algebraMapAlgebraicClosure A e}
  {j' : FinInProof (Fin g') →+ algebraMapAlgebraicClosure B e} {X : AddMonoidEndSubmoduleAltData M e ε (Fin g)}
    {Y : AddMonoidEndSubmoduleAltData M' e ε (Fin g')}
  {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A} {π' : ExplicitBoundsCarrier (Fin g') →+ AlgebraMapCarrier B}

theorem existsNumberField_4 [NumberField K] (A : IrredInlCondition K) (hε : ∀ t,
    e (ε t) = expInProof_3 t) (h : topologicalKrullDimUnbotD_3 A = g) :
    ∃ (M : intermediateFieldAlgebraicClosure_2) (_ : NumberField M) (X : AddMonoidEndSubmoduleAltData M e ε (Fin g)) (π : _),
      KerSubmoduleIsOfFinAddOrderData A X π := by
  obtain ⟨Ω, j, t⟩ := existsExpAlgebraMap_2 A e h
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := AdditiveOverSpecCarrier_2.toFunAdditive A (i := algebraMap K algebraicClosureInProof) e rfl
  have inj : Function.Injective io := injectiveInProof_10 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : algebraMapAlgebraicClosure A e} (q : n • y = 0) : ∃ P, io P = y :=
    pIdentity_6
      (isAlgebraicAlgebraicClosure explicitBoundsAbelianVariety) rfl z q
  have tor : ∀ {n} {a : ExplicitBoundsCarrier (Fin g)}, n • a ∈ submoduleInProof_55 _ →
    (m * n) • j (explicitBounds_6 a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (addSubgroupIffSubmodule_3.2 ha)
  choose π₀ hπ using fun a : ExplicitBoundsCarrier (Fin g) => show ∃ y, io y = j (addMonoidHomMk_2 g a) by
    obtain ⟨n, n0, hn⟩ := mNeSubmodule a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A :=
    AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (explicitBounds_6 a) := hπ
  have fx (σ : subgroupRingAut_3 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : subgroupRingAut_3 (e '' K) →* Module.End ℤ (algebraMapAlgebraicClosure A e) :=
    { toFun σ := (explicitBoundsAbelianVariety_2 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => AdditiveOverSpecCarrier_2.ext (by
        change specInProof_4 (RingHom.id ℂ) ≫ P.specInProof_2 = _
        simp [specInProof_4])
      map_mul' σ τ := LinearMap.ext fun P => AdditiveOverSpecCarrier_2.ext (by
        change specInProof_4 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.specInProof_2 =
          specInProof_4 (σ.1 : ℂ →+* ℂ) ≫ specInProof_4 (τ.1 : ℂ →+* ℂ) ≫ P.specInProof_2
        simp [specInProof_4]) }
  have existsCastSubmatrix (σ : subgroupRingAut_3 (e '' K)) (ν : algebraicClosureInProof_2 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := AdditiveOverSpecCarrier_2.ext (by
    change specInProof_4 (σ.1 : ℂ →+* ℂ) ≫ specInProof_4 e ≫ _ =
      specInProof_4 e ≫ specInProof_4 (ν.1 : algebraicClosureInProof →+* algebraicClosureInProof) ≫ _
    rw [← Category.assoc, ← Category.assoc, specIdentity_4, specIdentity_4]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, minpolyIdentity, lc, hΦ⟩ :=
    PermEquivPermPhaseData.MatrixEndKerQuotientAddGroupData.algebraicClosureDistinct (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := pIdentity_7 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := existsAlgebraicClosure e (fx σ)
      rw [existsCastSubmatrix σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.impMono_2 (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((minpolyIdentity.ex r).trans (hε r).symm)
  have overSpec (γ : algebraicClosureInProof_2 M) (σ : algebraicClosureInProof_2 K) (q : σ.1 = γ.1) (a a' : ExplicitBoundsCarrier (Fin g))
    (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := existsRingAut_3 e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, existsCastSubmatrix _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := Affine.pointsGtDepGt K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, PermEquivPermPhaseData.injectiveRingHom_4 minpolyIdentity c0 lc
    ⟨max m' (max m 2), ?_⟩, minpolyIdentity⟩, π, le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, overSpec, j, t, hπ⟩
  · rintro γ ⟨l, _, ι, l1, l2Impl⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine overSpec γ (restrictImpl le γ) rfl a a (AdditiveOverSpecCarrier_2.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ l2Impl (π a).overSpec_3 ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg AdditiveOverSpecCarrier_2.overSpec_3 (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact addSubgroupIffSubmodule_4.1
      (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, inlInr_2, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.surjective (io y)
    obtain ⟨a, rfl⟩ := xIdentity_52 inlInr_2.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end

end
