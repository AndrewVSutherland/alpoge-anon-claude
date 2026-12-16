import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbers2
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.InjectiveRingHom
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbers

open Module Matrix ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3
open AlgebraicNumberSetting hiding AlgebraicNumbers
open WithZeroAlgebraicClosureTheory (AlgebraicNumbers)
open scoped InnerProductSpace
noncomputable section
namespace ThetaConstants

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : snocLast} [NumberField M] {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers}
section
variable (q : n ≃ n')

def zMod_7 (a : V n') : V n := (a.1 ∘ q, a.2 ∘ q)

def aevalIff_2 : ZmultiplesCarrier n' →ₗ[ℚ] ZmultiplesCarrier n where
  toFun a := (a.1 ∘ q, a.2 ∘ q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem zModEqA_2 (a : V n) : zMod_7 q (zMod_7 q.symm a) = a := by ext <;> simp [zMod_7]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem aevalIffEqA (a : ZmultiplesCarrier n) : aevalIff_2 q (aevalIff_2 q.symm a) = a := by ext <;> simp [aevalIff_2]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem aevalIffMembership {a : ZmultiplesCarrier n'} (h : a ∈ submoduleInProof_19 n') : aevalIff_2 q a ∈ submoduleInProof_19 n :=
  ⟨fun i _ => h.1 (q i) trivial, fun i _ => h.2 (q i) trivial⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem symIdentity_65 (a b : V n') : sym (zMod_7 q a) (zMod_7 q b) = sym a b := by
  simp only [sym, zMod_7, comp_equiv_dotProduct_comp_equiv]

omit [DecidableEq n] [DecidableEq n'] in
theorem aevalIffIdentity_5 (a b : ZmultiplesCarrier n') : subIsSymm (aevalIff_2 q a) (aevalIff_2 q b) = subIsSymm a b :=
  congrArg₂ (· - ·) (comp_equiv_dotProduct_comp_equiv _ _ q) (comp_equiv_dotProduct_comp_equiv _ _ q)

omit [DecidableEq n] [DecidableEq n'] in
theorem submatrixIdentity_7 (Ω : Matrix n' n' ℂ) (x : n' → ℂ) : Ω.submatrix q q *ᵥ (x ∘ q) = (Ω *ᵥ x) ∘ q := by
  rw [submatrix_mulVec_equiv]
  congr 2
  funext i
  simp

omit [DecidableEq n] [DecidableEq n'] in
theorem submatrixIdentity_34 (Ω : Matrix n' n' ℂ) (a : V n') : mapsToIdentity (Ω.submatrix q q) (zMod_7 q a) = mapsToIdentity Ω a ∘ q :=
  congrArg (· + ofRealIdentity a.2 ∘ q) (submatrixIdentity_7 q Ω (ofRealIdentity a.1))

omit [DecidableEq n] [DecidableEq n'] in
theorem zModIdentity_222 (Ω : Matrix n' n' ℂ) (a : V n') :
    ofRealIdentity (zMod_7 q a).1 ⬝ᵥ mapsToIdentity (Ω.submatrix q q) (zMod_7 q a) = ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a := by
  rw [submatrixIdentity_34]
  exact comp_equiv_dotProduct_comp_equiv (ofRealIdentity a.1) (mapsToIdentity Ω a) q

omit [DecidableEq n] [DecidableEq n'] in
theorem intermediateFieldIdentity_77 (Ω : Matrix n' n' ℂ) (a : V n') : intermediateFieldInProof (Ω.submatrix q q) (zMod_7 q a) = intermediateFieldInProof Ω a := by
  rw [intermediateFieldInProof, intermediateFieldInProof, zModIdentity_222, submatrixIdentity_34]
  congr 1
  unfold ThetaCharacteristics.K.aevalIdentity_4
  rw [← (Equiv.arrowCongr q.symm (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun l => congrArg ex ?_
  rw [← comp_equiv_dotProduct_comp_equiv (fun i => (l i : ℂ)) _ q]
  congr 1
  exact congrArg (· + 2 • (mapsToIdentity Ω a ∘ q)) (submatrixIdentity_7 q Ω fun i => (l i : ℂ))

theorem submatrixInProof_2 (h : subringMvPolynomial Ω') : subringMvPolynomial (Ω'.submatrix q q) :=
  ⟨h.1.submatrix q, h.2.submatrix q.injective⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem submatrixGtZMod {F : V n' → ℂ} (h : mvPowerSeries_2 Ω' (submoduleInProof_19 n') F) :
    mvPowerSeries_2 (Ω'.submatrix q q) (submoduleInProof_19 n) fun a => F (zMod_7 q.symm a) := by
  obtain ⟨⟨f, f1, f2⟩, s⟩ := h
  refine ⟨⟨fun z => f (z ∘ q.symm), f1.comp (differentiable_pi.2 fun i => by fun_prop),
    fun a => ?_⟩, fun b hb => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ x, a = zMod_7 q x := ⟨_, (zModEqA_2 q a).symm⟩
    have := zModEqA_2 q.symm a
    rw [Equiv.symm_symm] at this
    simp only [this, zModIdentity_222, f2]
    rw [submatrixIdentity_34]
    congr 2
    funext i
    simp
  · refine (s _ (aevalIffMembership q.symm hb)).imp fun ε k => ⟨k.1, funext fun a => ?_⟩
    have := congrFun k.2 (zMod_7 q.symm a)
    simp only [algebraicIndependentEqZero, Pi.smul_apply] at this ⊢
    rw [← this, ← symIdentity_65 q.symm]
    rfl

end

theorem existsIntermediateField_3 (h : subringMvPolynomial Ω) (σ : RingAut ℂ) : ∃ Ω' F, subringMvPolynomial Ω' ∧ mvPowerSeries_2 Ω' (submoduleInProof_19 n) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n, (∀ l ∈ submoduleInProof_19 n, U l ∈ submoduleInProof_19 n) ∧ ∀ a, N • a ∈ submoduleInProof_19 n →
      σ (intermediateFieldInProof Ω (existsEncArr a)) = F (existsEncArr (U a)) ∧
        ∀ b, N • b ∈ submoduleInProof_19 n → σ (ex (subIsSymm a b : ℚ)) = ex (subIsSymm (U a) (U b) : ℚ) := by
  let q := Fintype.equivFin n
  obtain ⟨Ω', F, s, f, k⟩ := subgroupInProof_3.J.existsIntermediateField_2 (submatrixInProof_2 q.symm h) σ
  refine ⟨_, _, submatrixInProof_2 q s, submatrixGtZMod q f, fun N hN => ?_⟩
  obtain ⟨U, u1, primrecGtUnpair⟩ := k N hN
  have m : ∀ a, N • a ∈ submoduleInProof_19 n → N • aevalIff_2 q.symm a ∈ submoduleInProof_19 _ := fun a ha => by
    rw [← map_nsmul]
    exact aevalIffMembership _ ha
  refine ⟨aevalIff_2 q ∘ₗ U ∘ₗ aevalIff_2 q.symm, fun l hl => aevalIffMembership _ (u1 _ (aevalIffMembership _ hl)), fun a ha =>
    ⟨?_, fun b hb => ?_⟩⟩
  · rw [← intermediateFieldIdentity_77 q.symm]
    refine (primrecGtUnpair _ (m a ha)).1.trans (congrArg F ?_)
    exact (zModEqA_2 q.symm _).symm
  · rw [← aevalIffIdentity_5 q.symm, (primrecGtUnpair _ (m a ha)).2 _ (m b hb)]
    simp only [LinearMap.comp_apply, aevalIffIdentity_5]

theorem leftNeZeroOfMulInjective {c : ℂ} {θ : ZmultiplesCarrier n → AlgebraicNumbers} {Φ : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n ⧸ submoduleInProof_19 n)}
    (h : AlgebraicNumbersMatrixIntermediate e Ω c ε θ) (k : subgroupInProof_3.Lw ε θ Φ)
    (u : ∃ m, ∀ g : DualCondition M, PrimeAlgebraicNumbersCondition_5 m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    AlgebraicNumbersAddMonoidEndData ε θ Φ := by
  have hc : c ≠ 0 := left_ne_zero_of_mul (algebraicNumbersNeZero h 0).choose_spec
  refine ⟨fun r hr => EvenSubmoduleCardZmultiplesData.keyMvPolynomial e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.polynomialMvPolynomial] using intermediateFieldGt_2 h.sg (r := r) (by omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable AlgebraicNumbers := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgebraicNumbers).trans (by simp))
  obtain ⟨σ, hσ⟩ := algebraicNumbersIdentity_3 e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, f3Impl⟩ := existsIntermediateField_3 h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q => ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [algebraicIndependentEqZero, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (f3Impl N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.polynomialMvPolynomial, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end ThetaConstants

end
