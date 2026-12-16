import Mathlib.Algebra.Category.Grp.AB
import P.ExplicitAbelianVarieties.TorsionGaloisAction.Surjective
import P.ExplicitAbelianVarieties.TorsionGaloisAction.ExpCondition

section
open ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

variable {K M : intermediateFieldAlgebraicClosure_2} {A B C : IrredInlCondition K} {e : algebraicClosureInProof →+* ℂ} {ε : ℚ →
    algebraicClosureInProof} {g : ℕ} {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A}

private theorem existsAddMonoidHomMk_6 {L R : Type} [AddCommGroup L] [AddCommGroup R] {c : ℤ →+ R}
    (i : Function.Injective c)
    (D : L → L → R) (h₁ : ∀ x x' y, D (x + x') y = D x y + D x' y)
    (h₂ : ∀ x y y', D x (y + y') = D x y + D x y') (h : ∀ x y, ∃ z, D x y = c z) :
    ∃ β : L →ₗ[ℤ] L →ₗ[ℤ] ℤ, ∀ x y, D x y = c (β x y) := by
  choose z hz using h
  exact ⟨(AddMonoidHom.mk' (fun x => (AddMonoidHom.mk' (z x) fun y y' => i (by
    rw [map_add, ← hz, ← hz, ← hz, h₂])).toIntLinearMap) fun x x' => LinearMap.ext fun y => i
      (show c (z (x + x') y) = c (z x y + z x' y) by
        rw [map_add, ← hz, ← hz, ← hz, h₁])).toIntLinearMap,
    hz⟩

theorem powIdentity_776 {σ : RingAut ℂ} (i : σ Complex.I = Complex.I) {m : ℕ}
    (m0 : m ≠ 0) :
    ∃ (ζ : ℂ) (t : ℤ), (∀ x y : ℤ, σ (ζ ^ x) = ζ ^ y → (m : ℤ) ∣ y - (1 + 4 * t) * x) ∧
      ∀ z : ℤ, expInProof_3 ((((8 * m : ℕ) : ℝ)⁻¹ * (((8 * m : ℕ) : ℝ)⁻¹ * z) : ℝ) : ℂ) ^ (2 * (8 * m)) =
        ζ ^ z := by
  have n0 : 8 * m ≠ 0 := by omega
  have : NeZero (8 * m) := ⟨n0⟩
  have c0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m0
  have p := Complex.isPrimitiveRoot_exp _ n0
  have q : Complex.exp (2 * Real.pi * Complex.I / (8 * m : ℕ)) ^ (2 * m) = Complex.I := by
    rw [← Complex.exp_nat_mul]
    refine Eq.trans (congrArg _ ?_) Complex.exp_pi_div_two_mul_I
    push_cast
    field_simp
    ring
  have r : ∀ z : ℤ, expInProof_3 ((((8 * m : ℕ) : ℝ)⁻¹ * (((8 * m : ℕ) : ℝ)⁻¹ * z) : ℝ) : ℂ) ^ (2 *
    (8 * m)) =
      Complex.exp (2 * Real.pi * Complex.I / (8 * m : ℕ)) ^ z := fun z => by
    rw [expInProof_3, ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
    congr 1
    push_cast
    field_simp
  generalize Complex.exp _ = ζ at p q r
  obtain ⟨χ, -, hχ⟩ := p.eq_pow_of_pow_eq_one (ξ := σ ζ) (by rw [← map_pow, p.pow_eq_one, map_one])
  have k : ∀ x y : ℤ, σ (ζ ^ x) = ζ ^ y → ((8 * m : ℕ) : ℤ) ∣ y - χ * x := fun x y e => by
    rw [← p.zpow_eq_one_iff_dvd, zpow_sub₀ (p.ne_zero n0), ← e, map_zpow₀, ← hχ, _root_.zpow_mul,
      zpow_natCast, div_self (zpow_ne_zero _ (pow_ne_zero _ (p.ne_zero n0)))]
  obtain ⟨t, ht⟩ := k (2 * m : ℕ) (2 * m : ℕ) (by rw [zpow_natCast, q, i])
  have : (χ : ℤ) = 1 + 4 * -t := mul_left_cancel₀ (a := 2 * (m : ℤ)) (by omega) (by
    push_cast at ht
    linear_combination -ht)
  exact ⟨ζ, -t, fun x y e => Dvd.dvd.trans ⟨8, by push_cast; ring⟩ (this ▸ k x y e), r⟩

private theorem addEqPow_34 {L : Type} [AddCommGroup L] {β : ℕ →
    L →ₗ[ℤ] L →ₗ[ℤ] ℤ} {W : L →ₗ[ℤ] L}
    {t : ℤ}
    {r k : ℕ} (h : ∀ n x y, ((2 ^ r : ℕ) : ℤ) ∣
      β (n + 1) x y - (1 + 4 * t) * β n (x + 8 • W x) (y + 8 • W y)) :
    ∃ S : _ →+ _, ∀ i < k, ∃ z, β (i + 1) = β i + 4 • S (β i) + 2 ^ r • z := by
  refine ⟨AddMonoidHom.mk' (fun b => t • b + (1 + 4 * t) • (2 • b.compl₁₂ W .id +
    2 • b.compl₁₂ .id W + 16 • b.compl₁₂ W W)) fun b b' => LinearMap.ext₂ fun x y => by
      simp; ring, fun n _ => ?_⟩
  obtain ⟨z, hz⟩ := existsAddMonoidHomMk_6 (c := AddMonoidHom.mulLeft ((2 ^ r : ℕ) : ℤ))
    (mul_right_injective₀ (by positivity))
    (fun x y => β (n + 1) x y - (1 + 4 * t) * β n (x + 8 • W x) (y + 8 • W y))
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (h n)
  refine ⟨z, LinearMap.ext₂ fun x y => ?_⟩
  have := hz x y
  simp at this ⊢
  linear_combination this

private theorem existsKer {G : Type} [AddCommGroup G]
    {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : FinInProof (Fin g) →+ G} {φ : subgroupRingAut_3 (e '' K) →* Module.End ℤ G}
      (h : PermEquivPermPhaseData.MatrixEndKerQuotientAddGroupData Ω j φ)
    (σ : subgroupRingAut_3 (e '' K)) (f : ∀ a, j (8 • a) = 0 → φ σ (j a) = j a) [Module.Free ℤ j.ker]
    {m : ℕ} {c : ℝ} (natDegreeBound : ∀ x : FinInProof (Fin g), (8 * m) • c • x = x) :
    ∃ W : j.ker →ₗ[ℤ] j.ker, ∀ x, PermEquivPermPhaseData.ExplicitBoundsCondition_27 j φ σ.1 (c • (x + 8 • W x).1) (c • x.1) := by
  have isHomogeneousIdentity : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let v := Module.Free.chooseBasis ℤ j.ker
  choose w hw using fun x : j.ker => show ∃ w : j.ker, φ σ (j (c • (x + 8 • w).1)) = j (c • x.1) by
    obtain ⟨a, ha⟩ := (PermEquivPermPhaseData.memImp h isHomogeneousIdentity (c • x.1)).2
    have := f (m • a) (by
      rw [← mul_smul]; exact (PermEquivPermPhaseData.iffMapNsmulMapEqZeroIff isHomogeneousIdentity ha _).2 ((natDegreeBound _).symm ▸
        x.2))
    refine ⟨⟨m • a - m • c • x.1, ?_⟩, Eq.trans (congrArg _ (congrArg _ ?_)) ha.2⟩
    · rw [AddMonoidHom.mem_ker, map_sub, ← this, map_nsmul, map_nsmul, map_nsmul, ← ha.2, sub_self]
    · change c • (x.1 + 8 • (_ - _)) = a
      rw [smul_sub, ← mul_smul, ← mul_smul, natDegreeBound, add_sub_cancel, smul_comm, natDegreeBound]
  · let p : j.ker →ₗ[ℤ] G :=
      ((j.comp (DistribSMul.toAddMonoidHom _ c)).comp j.ker.subtype).toIntLinearMap
    refine ⟨v.constr ℤ (w ∘ v), fun x => ⟨σ.2, LinearMap.congr_fun (v.ext
      (f₁ := φ σ ∘ₗ p ∘ₗ (.id + 8 • v.constr ℤ (w ∘ v))) (f₂ := p) fun r => ?_) x⟩⟩
    simpa [p] using hw (v r)

theorem expCondition_9 [NumberField K] {G : Type} [AddCommGroup G]
    {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : FinInProof (Fin g) →+ G} {φ : subgroupRingAut_3 (e '' K) →* Module.End ℤ G}
      (h : PermEquivPermPhaseData.MatrixEndKerQuotientAddGroupData Ω j φ)
    (σ : subgroupRingAut_3 (e '' K)) (f : ∀ a, j (8 • a) = 0 →
      φ σ (j a) = j a) (i : σ.1 Complex.I = Complex.I) :
    PermEquivPermPhaseData.ExpCondition_16 j φ (linearMapBilinForm g) σ.1 := by
  have isHomogeneousIdentity : ∀ s : subgroupRingAut_3 (e '' K), ∀ z ∈ K, s.1 (e z) = e z :=
    fun s z hz => s.2 _ ⟨z, hz, rfl⟩
  choose B F a1 _ a3 using fun n : ℕ => PermEquivPermPhaseData.expIdentity_65 h (isHomogeneousIdentity (σ ^ n))
  have pr := fun n => PermEquivPermPhaseData.expCondition_2 (isHomogeneousIdentity _) (a1 n) fun m m0 =>
    let ⟨U, _, k⟩ := a3 n m m0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩
  obtain ⟨S, hS⟩ := PermEquivPermPhaseData.existsAlgebraicClosureRingAut h
  obtain ⟨γ, hγ⟩ := existsAlgebraicClosure e (isHomogeneousIdentity σ)
  obtain ⟨k, mvPolynomialInProof, hk⟩ := powEqA_4 S γ.1
  have finrankEqSubmodule : ∀ (n : ℕ) z, (σ ^ n).1 (e z) = e ((γ ^ n).1 z) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun z => by rw [pow_succ, pow_succ]; exact (congrArg _ (hγ z)).trans (ih _)
  have b0Impl := PermEquivPermPhaseData.bIdentity_28 h (isHomogeneousIdentity _) (pr 0) (hS (γ ^ 0) (fun _ _ =>
    rfl) _ (finrankEqSubmodule 0))
  have bkImpl := PermEquivPermPhaseData.bIdentity_28 h (isHomogeneousIdentity _) (pr k) (hS (γ ^ k) hk _ (finrankEqSubmodule k))
  have : Module.Finite ℤ j.ker := by
    have := Module.Finite.span_of_finite ℤ (Set.finite_range (basisFunProd g))
    exact .of_injective (Submodule.inclusion (p := j.ker.toIntSubmodule)
      (p' := Submodule.span ℤ (Set.range (basisFunProd g)))
        (h.ker.1.trans (addSubgroupLeG
        (G := (Submodule.span ℤ (Set.range (basisFunProd g))).toAddSubgroup) fun i =>
          Submodule.subset_span ⟨i, rfl⟩)))
      (Submodule.inclusion_injective _)
  have : Module.Free ℤ j.ker := Module.free_of_finite_type_torsion_free'
  choose β hβ using fun n => existsAddMonoidHomMk_6 (c := Int.castAddHom ℝ) Int.cast_injective
    (fun x y : j.ker => B n x y) (by simp) (by simp) fun x y => a1 n _ x.2 _ y.2
  have key := endMvPolynomialEq β mvPolynomialInProof (LinearMap.ext₂ fun x y => Int.cast_injective (α := ℝ)
    ((hβ k x y).symm.trans (by rw [bkImpl, ← b0Impl]; exact hβ 0 x y))) fun r => by
    obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ r := ⟨_, rfl⟩
    have m0 : m ≠ 0 := hm ▸ pow_ne_zero _ two_ne_zero
    have n0 : 8 * m ≠ 0 := by omega
    obtain ⟨ζ, t, z1Impl, z2Impl⟩ := powIdentity_776 i m0
    obtain ⟨c, hc⟩ : ∃ c, c = ((8 * m : ℕ) : ℝ)⁻¹ := ⟨_, rfl⟩
    rw [← hc] at z2Impl
    have natDegreeBound : ∀ x : FinInProof (Fin g), (8 * m) • c • x = x :=
      hc ▸ PermEquivPermPhaseData.xIdentity_92 n0
    have d0 : ∀ x : j.ker, j ((8 * m) • c • x.1) = 0 := fun x => (natDegreeBound _).symm ▸ x.2
    obtain ⟨W, hW⟩ := existsKer h σ f natDegreeBound
    refine addEqPow_34 (W := W) (t := t) (hm ▸ fun n x y => z1Impl _ _ ?_)
    obtain ⟨a, ha⟩ :=
      (PermEquivPermPhaseData.memImp h (isHomogeneousIdentity (σ ^ n)) (c • (x + 8 • W x).1)).2
    obtain ⟨b, hb⟩ :=
      (PermEquivPermPhaseData.memImp h (isHomogeneousIdentity (σ ^ n)) (c • (y + 8 • W y).1)).2
    have a0 := (PermEquivPermPhaseData.iffMapNsmulMapEqZeroIff (isHomogeneousIdentity _) ha _).2 (d0 _)
    have b0Impl := (PermEquivPermPhaseData.iffMapNsmulMapEqZeroIff (isHomogeneousIdentity _) hb _).2 (d0 _)
    have e1 := pr n _ _ _ _ _ n0 a0 b0Impl ha hb
    have e2 := pr (n + 1)
    rw [pow_succ'] at e2
    replace e2 :=
      e2 _ _ _ _ _ n0 a0 b0Impl (PermEquivPermPhaseData.aInProof_4 ha (hW x))
      (PermEquivPermPhaseData.aInProof_4 hb (hW y))
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hβ] at e1 e2
    rw [← z2Impl, ← z2Impl]
    exact (congrArg σ.1 e1).symm.trans e2
  obtain ⟨m, m0, hm⟩ := h.ker.2
  have := pr 1
  rwa [pow_one, aIdentity_39 (A := B 1) (A' :=
    B 0) m0 fun r s => (hβ 1 ⟨_, hm _ (addSubgroupMembership_7 r)⟩
    ⟨_, hm _ (addSubgroupMembership_7 s)⟩).trans (by rw [key, ← hβ]), b0Impl] at this

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end

section
open ExplicitBounds.RingAutContinuousTheory ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

variable {K M : intermediateFieldAlgebraicClosure_2} {A B C : IrredInlCondition K} {e : algebraicClosureInProof →+* ℂ} {ε : ℚ →
    algebraicClosureInProof} {g : ℕ} {X : AddMonoidEndSubmoduleAltData M e ε (Fin g)}
  {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A}

variable (ε A) in
def ExplicitBoundsAbelianVariety (γ : algebraicClosureInProof_2 K) : Prop :=
  (∀ P : AlgebraMapCarrier A, 8 • P = 0 → γ • P = P) ∧ γ.1 (ε (1 / 8)) = ε (1 / 8)

variable (X π) in
def ExpDifferentiableCondition (γ : algebraicClosureInProof_2 K) : Prop :=
  ∃ F, DifferentiableExpCondition X.Ω 1 F ∧
  (∀ l, π l = 0 → expDifferentiable 1 (explicitBounds_6 (16 • l)) F = F) ∧
  ∀ N : ℕ, N ≠ 0 → ∃ (U : ExplicitBoundsCarrier (Fin g) →ₗ[ℚ] ExplicitBoundsCarrier (Fin g)) (d : ℂ), ∀ a, π (N • a) = 0 →
    γ • π a = π (U a) ∧ e (γ.1 (X.θ a)) = d * F (explicitBounds_6 (U a)) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (explicitBounds_7 a b)) = ε (explicitBounds_7 (U a) (U b))

open CategoryTheory in
theorem KerSubmoduleIsOfFinAddOrderData.kerAlgebraMap [NumberField K] (h : KerSubmoduleIsOfFinAddOrderData A X π)
    {γ : algebraicClosureInProof_2 K} (f : ExplicitBoundsAbelianVariety A ε γ) : ExpDifferentiableCondition X π γ := by
  obtain ⟨j, t, hπ⟩ := h.analyticAtGtPolynomial
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := AdditiveOverSpecCarrier_2.toFunAdditive A (i := algebraMap K algebraicClosureInProof) e rfl
  replace hπ : ∀ a, io (π a) = j (explicitBounds_6 a) := hπ
  have inj : Function.Injective io := injectiveInProof_10 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : algebraMapAlgebraicClosure A e} (q : n • y = 0) : ∃ P, io P = y :=
    pIdentity_6
      (isAlgebraicAlgebraicClosure explicitBoundsAbelianVariety) rfl z q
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
  have ga : PermEquivPermPhaseData.MatrixEndKerQuotientAddGroupData X.Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := pIdentity_7 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := existsAlgebraicClosure e (fx σ)
      rw [existsCastSubmatrix σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.impMono_2 (fx σ)⟩
  obtain ⟨σ, hσ⟩ := existsRingAut_3 e γ.1
  have isHomogeneousIdentity : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have pr := expCondition_9 ga ⟨σ, PermEquivPermPhaseData.explicitBoundsMem isHomogeneousIdentity⟩
    (fun a ha => by
    rw [map_nsmul] at ha
    obtain ⟨P, hP⟩ := alg (by decide) ha
    rw [← hP, existsCastSubmatrix _ γ hσ, f.1 P (inj (by rw [map_nsmul, hP, ha, map_zero]))]) (by
    have : Complex.I = e (ε (1 / 8)) ^ 4 := by
      rw [X.minpolyIdentity.ex, expInProof_3, ← Complex.exp_nat_mul, ← Complex.exp_pi_div_two_mul_I]
      congr 1
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
      ring
    change σ _ = _
    rw [this, map_pow, hσ, f.2])
  obtain ⟨B, F, a1, a2, a3⟩ := PermEquivPermPhaseData.expIdentity_65 ga isHomogeneousIdentity
  obtain rfl :=
    PermEquivPermPhaseData.bIdentity_28 ga isHomogeneousIdentity
    (PermEquivPermPhaseData.expCondition_2 isHomogeneousIdentity a1 fun n n0 => let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) pr
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  refine ⟨F, f1, fun l hl => ?_, fun N inlInr_2 => ?_⟩
  · rw [explicitBoundsIdentity_15, Nat.cast_smul_eq_nsmul]
    exact f2 _ ((hπ l).symm.trans (by rw [hl, map_zero]))
  obtain ⟨U, d, hU⟩ := a3 (N * 4) (by positivity)
  have four : ∀ x : FinInProof (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by module
  have l1 : ∀ a, π (N • a) = 0 → j ((N * 4) • (4 : ℝ)⁻¹ • explicitBounds_6 a) = 0 := fun a ha => by
    rw [mul_smul, four, ← Nat.cast_smul_eq_nsmul ℝ, ← explicitBoundsIdentity_15, ← hπ, ha, map_zero]
  have l2Impl : ∀ a, j (N • a) = 0 → j ((N * 4) • a) = 0 := fun a ha => by
    rw [mul_smul, smul_comm, map_nsmul, ha, smul_zero]
  obtain ⟨U₁, v₁, -⟩ := submoduleMembership_43 (U := m • U) fun l hl => by
    obtain ⟨_, q⟩ := (hU (m • l) (l2Impl _ (by rw [map_nsmul, k₂ l hl, smul_zero]))).1
    rw [k₂ l hl, map_zero, map_nsmul] at q
    exact k₁ q.symm
  have v : ∀ a, explicitBounds_6 (((m : ℚ)⁻¹ • U₁) a) = U (explicitBounds_6 a) := fun a => by
    rw [LinearMap.smul_apply, explicitBoundsEq_3, v₁, LinearMap.smul_apply,
      ← Nat.cast_smul_eq_nsmul ℝ,
      Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m0)]
  have c0 : X.c ≠ 0 := fun c => X.minpolyIdentity.sg.valueNeZero_35
    (X.minpolyIdentity.sg.isOpenUnivDifferentiableOnConst.continuousInProof.ext_on denseInProof_9
      continuous_const fun x hx => by
      obtain ⟨a, rfl⟩ := xIdentity_11 hx
      exact (X.minpolyIdentity.polynomialMvPolynomial a).trans (by rw [c, zero_mul]; rfl))
  refine ⟨(m : ℚ)⁻¹ • U₁, (σ X.c)⁻¹ * d, fun a ha => ⟨inj ?_, ?_, fun b hb => e.injective ?_⟩⟩
  · obtain ⟨_, q⟩ := (hU (explicitBounds_6 a) (l2Impl _ (by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← explicitBoundsIdentity_15, ← hπ, ha, map_zero]))).1
    rw [hπ, v, ← q, ← hπ]
    exact (existsCastSubmatrix _ γ hσ _).symm
  · have := (hU _ (l1 a ha)).2.1
    rw [← map_nsmul, four, X.minpolyIdentity.polynomialMvPolynomial, map_mul, hσ] at this
    rw [v, mul_assoc, ← this, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]
  · have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [linearMapBilinForm, LinearMap.mk₂_apply] at this
    simp only [map_smul, explicitBoundsIdentity, explicitBoundsIdentity_2] at this
    rw [← hσ, X.minpolyIdentity.ex, X.minpolyIdentity.ex, ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast,
      ← dotProductEq_8,
      ← dotProductEq_8, v, v]
    convert this using 3 <;> push_cast <;> ring

end ExplicitBounds.AbelianVarietyImpl.IsAlgClosedValuationPrimesCondition

end

end
