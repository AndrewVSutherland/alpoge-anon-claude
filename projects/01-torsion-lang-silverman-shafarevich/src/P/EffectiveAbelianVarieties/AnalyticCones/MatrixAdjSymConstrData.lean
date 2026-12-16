import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.MatrixCondition
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.Matrix

namespace subgroupInProof_3

open AlgebraicNumberSetting ChartsAndUniformization ThetaCharacteristics.K Matrix
set_option linter.unusedSectionVars false
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : snocLast} [NumberField M]
  {E : ℚ → AlgebraicNumbers} {θ : ZmultiplesCarrier n → AlgebraicNumbers} {Φ : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n ⧸ ChartsAndUniformization.submoduleInProof_19 n)} {θ' : ZmultiplesCarrier n' → AlgebraicNumbers}
  {Φ' : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n' ⧸ ChartsAndUniformization.submoduleInProof_19 n')} {e : AlgebraicNumbers →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}
section
omit [DecidableEq n] [DecidableEq n']

noncomputable def compLeftProdMap (l : ℝ →ₗ[ℚ] ℚ) : V n →ₗ[ℚ] ZmultiplesCarrier n := (l.compLeft n).prodMap (l.compLeft n)

noncomputable def addMonoidHomMk_4 : ZmultiplesCarrier n →ₗ[ℚ] V n := (AddMonoidHom.mk' existsEncArr addIdentity_71).toRatLinearMap

omit [Fintype n] in
theorem mulCommSmulDefEq (l : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : ZmultiplesCarrier n) : compLeftProdMap l (t • existsEncArr a) = l t • a := by
  have : ∀ q : ℚ, l (t * q) = l t * q := fun q => by
    rw [mul_comm t, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  ext i <;> simp [compLeftProdMap, existsEncArr, this]

omit [Fintype n] in
theorem xEqY_90 {x y : V n} (h : ∀ l, compLeftProdMap l x = compLeftProdMap l y) : x = y := by
  have : ∀ s t : ℝ, (∀ l : ℝ →ₗ[ℚ] ℚ, l s = l t) → s = t := fun s t e => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => by rw [map_sub, e, sub_self])
  exact Prod.ext (funext fun i => this _ _ fun l => congrFun (congrArg Prod.fst (h l)) i)
    (funext fun i => this _ _ fun l => congrFun (congrArg Prod.snd (h l)) i)

theorem reprEqZ : ∃ (b : Module.Basis (n ⊕ n) ℝ (V n)) (b' : Module.Basis (n ⊕ n) ℚ (ZmultiplesCarrier n)),
    (∀ i, existsEncArr (b' i) = b i) ∧ ∀ a ∈ ChartsAndUniformization.submoduleInProof_19 n, ∀ i, ∃ z : ℤ, b'.repr a i = z := by
  classical
  refine ⟨(Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n), (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n),
    fun i => ?_, fun a ha i => ?_⟩
  · rcases i with i | i <;> ext j <;> simp [existsEncArr, Pi.single_apply, apply_ite]
  · obtain ⟨l, rfl⟩ := PadicAlgClRingAutTheory.isIntegralIff_2.1 ha
    rcases i with i | i <;> simp

theorem sumReprSumInduction {p : V n → Prop} (h₀ : p 0) (h₁ : ∀ x y, p x → p y → p (x + y))
    (h₂ : ∀ (t : ℝ) a, p (t • existsEncArr a)) (x) : p x := by
  obtain ⟨b, b', e, -⟩ := reprEqZ (n := n)
  rw [← b.sum_repr x]
  exact Finset.sum_induction _ p h₁ h₀ fun i _ => e i ▸ h₂ _ _

theorem existsConstrLinearMap (φ : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n') : ∃ φ' : V n →ₗ[ℝ] V n', (∀ a, φ' (existsEncArr a) = existsEncArr (φ a)) ∧
    ∀ l x, compLeftProdMap l (φ' x) = φ (compLeftProdMap l x) := by
  obtain ⟨b, b', e, -⟩ := reprEqZ (n := n)
  have k : ∀ a, b.constr ℝ (fun i => existsEncArr (φ (b' i))) (existsEncArr a) = existsEncArr (φ a) := LinearMap.congr_fun (b'.ext
    (f₁ := ((b.constr ℝ fun i => existsEncArr (φ (b' i))).restrictScalars ℚ).comp addMonoidHomMk_4)
    (f₂ := addMonoidHomMk_4.comp φ) fun i => by
      change b.constr ℝ _ (existsEncArr (b' i)) = _
      rw [e, b.constr_basis]
      rfl)
  refine ⟨_, k, fun l => sumReprSumInduction (by simp) (fun x y p q => by simp only [map_add, p, q])
    fun t a => ?_⟩
  rw [map_smul, k, mulCommSmulDefEq, mulCommSmulDefEq, map_smul]

end

structure MatrixAdjSymConstrData (Ω : Matrix n n ℂ) (P : V n ≃ₗ[ℝ] (n → ℂ)) (J : V n →ₗ[ℝ] V n)
    (j : (ℝ →ₗ[ℚ] ℚ) → ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n) : Prop where
  p : ∀ a, P a = mapsToIdentity Ω a
  i : ∀ a, P (J a) = Complex.I • P a
  j : ∀ l a, j l a = compLeftProdMap l (J (existsEncArr a))
  adj : ∀ a b, sym (J a) b = sym (J b) a
  pos : ∀ a ≠ 0, 0 < sym (J a) a

theorem existsSymDistinctInjective (h : subringMvPolynomial Ω) : ∃ P J j, MatrixAdjSymConstrData Ω P J j := by
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  obtain ⟨J, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := symDistinct_3 h
  rw [← hP] at j1Impl
  let J' : V n →ₗ[ℝ] V n := ⟨⟨J, fun a b => P.injective (by simp only [j1Impl, map_add, smul_add])⟩,
    fun t a => P.injective (by simp only [j1Impl, map_smul, RingHom.id_apply]; exact smul_comm _ _ _)⟩
  exact ⟨P.toLinearEquiv, J', fun l => compLeftProdMap l ∘ₗ J'.restrictScalars ℚ ∘ₗ addMonoidHomMk_4, congrFun hP, j1Impl,
    fun _ _ => rfl, fun a b => (j2Impl a b).2, hValuationSubringGtPowerSeries⟩

variable {P : V n ≃ₗ[ℝ] (n → ℂ)} {J : V n →ₗ[ℝ] V n} {j : (ℝ →ₗ[ℚ] ℚ) → ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n}
  {P' : V n' ≃ₗ[ℝ] (n' → ℂ)} {J' : V n' →ₗ[ℝ] V n'} {j' : (ℝ →ₗ[ℚ] ℚ) → ZmultiplesCarrier n' →ₗ[ℚ] ZmultiplesCarrier n'}

theorem MatrixAdjSymConstrData.natDegreeNeEval (h : MatrixAdjSymConstrData Ω P J j) (h' : MatrixAdjSymConstrData Ω' P' J' j') {φ : ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n'} :
    MatrixCondition_7 Ω Ω' φ ↔ ∀ l a, φ (j l a) = j' l (φ a) := by
  obtain ⟨φ', p, q⟩ := existsConstrLinearMap φ
  constructor
  · rintro ⟨N, hN⟩ l a
    have : ∀ x, P' (φ' x) = N *ᵥ P x := sumReprSumInduction (by simp)
      (fun x y p q => by simp only [map_add, p, q, mulVec_add]) fun t a => by
        rw [map_smul, map_smul, map_smul, mulVec_smul, p, h.p, h'.p, hN]
    rw [h.j, h'.j, ← q, ← p]
    refine congrArg _ (P'.injective ?_)
    rw [this, h.i, h'.i, this, mulVec_smul]
  · intro k
    have c : ∀ x, φ' (J x) = J' (φ' x) := sumReprSumInduction (by simp)
      (fun x y p q => by simp only [map_add, p, q]) fun t a => by
        simp only [map_smul]
        exact congrArg _ (xEqY_90 fun l => by rw [q, ← h.j, k, h'.j, p])
    have c' : ∀ z, P' (φ' (P.symm (Complex.I • z))) = Complex.I • P' (φ' (P.symm z)) := fun z => by
      rw [← h'.i, ← c]
      refine congrArg _ (congrArg _ (P.injective ?_))
      rw [h.i, P.apply_symm_apply, P.apply_symm_apply]
    let f : (n → ℂ) →ₗ[ℂ] n' → ℂ := ⟨⟨fun z => P' (φ' (P.symm z)), fun _ _ => by
      simp only [map_add]⟩, fun s z => by
        have e : ∀ {m : Type} (z : m → ℂ), s • z = s.re • z + s.im • Complex.I • z := fun z => by
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
          linear_combination (-z i) * Complex.re_add_im s
        simp only [RingHom.id_apply]
        rw [e, e]
        simp only [map_add, map_smul, c']⟩
    refine ⟨LinearMap.toMatrix' f, fun a => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← h.p, ← h'.p, ← p]
    exact congrArg _ (congrArg _ (P.symm_apply_apply _).symm)

end subgroupInProof_3
