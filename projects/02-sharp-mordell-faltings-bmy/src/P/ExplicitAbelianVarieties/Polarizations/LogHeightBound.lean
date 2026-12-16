import P.ExplicitAbelianVarieties.GoodReduction.ExistsIsThetaCastSmulEqNsmul

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open MvPolynomial Height Module

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : UniformlyEncardCondition g k C Γ}
  {F F' F'' G G' : FinInProof (Fin g) → ℂ} {σ τ : Γ} {ω : ℂ} {ψ : ι → FinInProof (Fin g) →
    ℂ} {f : (Fin g → ℂ) → ι → ℂ}
  {Λ : AddSubgroup (Fin g → ℂ)}

theorem UniformlyEncardCondition.IsThetaGenEvalIdentityActionData.sumNeLogHeight_2 [Fintype ι] [DecidableEq ι] (s : X.IsThetaGenEvalIdentityActionData ψ) {r : ℕ}
    (M₀ : M ≠ 0) (hM : 16 * k * r * k ∣ M) (h : X.LowOrbitRangeActionData M B ω) (low : ∀ i,
      X.IsAlgebraicLowActionData M B' (ψ i)) {K : Type} [Field K]
    [NumberField K] (e : K →+* ℂ) (fixed : ∀ z, IsAlgebraic ℚ z → (∀ σ : Γ, σ.1 z = z) →
      z ∈ e.range)
    {Q : MvPolynomial ι ℂ} (hQ : Q.IsHomogeneous r) (zero : ∀ x, eval (fun i => ψ i x) Q = 0)
      {y : ι → ℂ}
    (ne : eval y Q ≠ 0) : ∃ v : (Fin r → ι) → K, (∀ x, ∑ μ, e (v μ) * ∏ j, ψ (μ j) x = 0) ∧
      ∑ μ, e (v μ) * ∏ j, y (μ j) ≠ 0 ∧ ∀ μ,
        logHeight₁ (v μ) ≤ ((Fintype.card ι ^ r) ^ 2 * (actionInProof_2 B (r * B') + 1) * finrank ℚ K :
          ℕ) := by
  obtain ⟨w, rfl⟩ := ModelTranscendentalCondition.finsuppMemSupport r Q hQ
  simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at zero ne
  obtain ⟨n, hn, a, ha⟩ := submoduleIdentity_19 h.orbit
  let T := {x // X.map (M • x) = 0}
  let row : T → (Fin r → ι) → ℂ := fun x μ => ∏ j, ψ (μ j) x
  have conj : ∀ (σ : Γ) (x : T), ∃ x' : T, ∀ μ, σ.1 (row x μ) = row x' μ := fun σ x => by
    obtain ⟨x', h₁, h₂⟩ := UniformlyEncardCondition.supportIdentity_3 σ⁻¹ M₀ x.2
    refine ⟨⟨x', h₁⟩, fun μ => (map_prod _ _ _).trans (Finset.prod_congr rfl fun j _ => ?_)⟩
    rw [h₂ _ _ (s.subsingletonElimInProof _ _)]
    exact σ.1.apply_symm_apply _
  have traces :=
    fun x : T => ha ((Fin r → ι) → ℂ) (fun σ => σ.1.toAddMonoidHom.compLeft _) (fun _ _ _ => rfl)
    (fun σ c v => funext fun μ => map_mul σ.1 c (v μ)) (row x) fun σ hσ => funext fun μ =>
      (map_prod σ.1 _ _).trans (Finset.prod_congr rfl fun j _ =>
        ((s.subsingletonElimInProof σ _).mulSmulAIdentityEq M₀ (h.fixed σ hσ) x.2).symm)
  let t : T × Fin n → (Fin r → ι) → ℂ := fun l μ => ∑ j, (a j).1 ω ^ (l.2 : ℕ) * (a j).1 (row l.1 μ)
  have ht : ∀ l, t l = ∑ j, (a j).1 ω ^ (l.2 : ℕ) • (a j).1.toAddMonoidHom.compLeft _ (row l.1) :=
    fun l =>
    funext fun μ => by rw [Finset.sum_apply]; rfl
  have hMulIdentity_42 : ∀ l μ, NumberFieldLogHeightCondition_3 (actionInProof_2 B (r * B')) (t l μ) := fun l μ =>
    NumberFieldLogHeightCondition_3.trace hn (l.2.2.le.trans hn) (fun j => h.low.map _) fun j =>
      (Nat.cast_mul (α := ℝ) r B' ▸ NumberFieldLogHeightCondition_3.inlMemInr fun i => (low (μ i)).low _ l.1.2).map _
  choose ρ hρ using fun l μ => fixed (t l μ) (hMulIdentity_42 l μ).isAlgebraicAdjoin_4 fun σ => by
    have := congrFun ((traces l.1).1 l.2 σ) μ
    rwa [← ht l] at this
  obtain ⟨v, h₁, h₂, ⟨μ₀, h₃⟩, h₄⟩ := ModelTranscendentalCondition.sumNeLogHeight e ρ (by positivity)
    (fun l => logHeightLeCard_2 (i := e) fun μ => hρ l μ ▸ hMulIdentity_42 l μ) (fun μ => ∏ j,
      y (μ j)) w (fun l => by
      choose x hx using fun j => conj (a j) l.1
      simp only [hρ, t, hx, Finset.mul_sum, mul_left_comm (w _)]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, zero, mul_zero]) ne
  refine ⟨v, fun x => ?_, h₂, fun μ => ?_⟩
  · have hom : (∑ μ, MvPolynomial.C (e (v μ)) * ∏ j,
      MvPolynomial.X (μ j) : MvPolynomial ι ℂ).IsHomogeneous r :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
        simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
          isHomogeneous_X ℂ (μ j)) _
    have sec := WittVectorMvPolynomialCondition.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).formInProof) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (UniformlyEncardCondition.fEqZero_2 sec M₀ hM fun x hx => ?_) x
    let L : ((Fin r → ι) → ℂ) →ₗ[ℂ] ℂ := Fintype.linearCombination ℂ fun μ => e (v μ)
    have : row ⟨x, hx⟩ ∈ LinearMap.ker L := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      have := congrArg e (h₁ (⟨x, hx⟩, i))
      simp only [map_sum, map_mul, hρ, map_zero] at this
      refine (congrArg L (ht (⟨x, hx⟩, i))).symm.trans ?_
      rw [← this, Fintype.linearCombination_apply]
      exact Finset.sum_congr rfl fun μ _ => mul_comm _ _) (traces ⟨x, hx⟩).2
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at this
    exact (Finset.sum_congr rfl fun μ _ => mul_comm _ _).trans this
  · have e₁ : ![v μ, 1] = v ∘ ![μ, μ₀] := by
      ext i
      fin_cases i <;> simp [h₃]
    rw [logHeight₁_eq_logHeight, e₁]
    refine ((logHeight_comp_le _ _).trans h₄).trans_eq ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring

end ExplicitAbelianVarieties

end

section

open ExplicitBounds ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitAbelianVarieties

open Height Module

theorem mulLeMulPowLePowLeftLe {g b N : ℕ} (N₀ : N ≠ 0) (h : g ≤ b) :
    denseInProof g N ≤ denseInProof b N :=
  Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _).trans
    (Nat.pow_le_pow_right (by positivity) h))

variable {K : intermediateFieldInProof_5} [NumberField K]

theorem zMemAlgebraMap (e : AlgebraicClosureCarrier →+* ℂ) {z : ℂ} (hz : IsAlgebraic ℚ z)
    (h : ∀ σ : subgroupRingAut_2 (e '' K), σ.1 z = z) : z ∈ (e.comp (algebraMap K AlgebraicClosureCarrier)).range := by
  obtain ⟨w, rfl⟩ := GroundNumberFieldCondition.xIdentity_10 e hz
  refine ⟨⟨w, zMemK_3 fun γ => ?_⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := existsRingAut e γ.1
  exact e.injective ((hσ w).symm.trans (h ⟨σ, by
    rintro _ ⟨x, hx, rfl⟩
    rw [hσ, γ.2 x hx]⟩))

theorem AlgebraicNumbersChartOpensComplex.ChartMvPolynomialChartAtSourceData.logHeightBound_24 (frames : NumberFieldZModCarrierCondition) (linear : NumberFieldAlgebraicNumbersCondition)
    {A : OverSpecGrpData K} {e : AlgebraicClosureCarrier →+* ℂ}
    {g k b n B : ℕ} {F : AlgebraicNumbersChartOpensComplex A e g} {X : UniformlyEncardCondition g k _ _} (cover : F.ChartMvPolynomialChartAtSourceData X) (hg : g ≤ b)
    (hK : finrank ℚ K ≤ n) {c ω : ℂ} (c₀ : c ≠ 0) (h : X.LowOrbitRangeActionData (framesInProof g k) B ω)
    (low : ∀ b, X.IsAlgebraicLowActionData (framesInProof g k) B (c • X.evalIdentity_10 b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (framesInProof g k • x) = 0 → σ (c * X.evalIdentity_10 b x) = c * X.evalIdentity_10 b x) :
    XIdentityAlgebraicNumbersCondition (framesInProof_2 b n k B) (logHeight₁ · ≤ framesInProof_2 b n k B) A := by
  have k₀ := X.ne_zero
  have M₀ : framesInProof g k ≠ 0 := by
    unfold framesInProof denseInProof
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ :=
    UniformlyEncardCondition.existsOrbitLin M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.existsIsThetaCastSmulEqNsmul
  obtain ⟨A', ch, iso, origin, points⟩ :=
    flatLeCard frames linear cover s model fun i => (hψ i).isAlgebraicAdjoin
  have zero : X.map (framesInProof g k • 0) = 0 := by simp
  choose o ho using fun i =>
    zMemAlgebraMap (K := K) e ((hψ i).low 0 zero).isAlgebraicAdjoin_4 fun σ => by
    simpa using s.subsingletonElimInProof σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := mulLeMulPowLePowLeftLe (N := 16 * k) (by omega) hg
  have value (v : (Fin (denseInProof g (16 * k)) → Fin m) → K) (y : Fin m → AlgebraicClosureCarrier) :
      e (∑ μ, (v μ : AlgebraicClosureCarrier) * ∏ j, y (μ j)) = ∑ μ, e.comp (algebraMap K AlgebraicClosureCarrier) (v μ) * ∏ j,
        (e ∘ y) (μ j) := by simp
  refine XIdentityAlgebraicNumbersCondition.originPoints ⟨m, by unfold framesInProof_2; omega, denseInProof g (16 * k),
    by unfold framesInProof_2; omega, ch, o, {v | (∀ x, ∑ μ, e.comp (algebraMap K AlgebraicClosureCarrier) (v μ) * ∏ j,
      ψ (μ j) x = 0) ∧
      ∀ μ, logHeight₁ (v μ) ≤ framesInProof_2 b n k B}, origin _ (funext ho), fun i => ?_, fun _ hvImpl =>
        hvImpl.2,
    fun y => (points y).trans (and_congr_right fun y₀ => ⟨?_, fun hy => by_contra fun off =>
      ?_⟩)⟩ iso
  · refine (NumberFieldLogHeightCondition_3.logHeightLeFinrank_5 (ho i ▸ (hψ i).low 0 zero)).trans ?_
    have := Nat.mul_le_mul_left (actionInProof_2 B B) hK
    rw [← Nat.cast_mul, Nat.cast_le, framesInProof_2]
    omega
  · rintro ⟨z, a, hz⟩ v hvImpl
    obtain ⟨P, hP⟩ := X.pNeEval.existsToFunMapAdd
    obtain ⟨x, rfl⟩ := P.surjective z
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((value v y).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t),
      map_zero,
      ← Finset.mul_sum, hvImpl.1, mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.isHomogeneousIffClosure s (y := e ∘ y)
      (fun h0 => y₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun z a
        hz => off ⟨z, a, hz⟩
    obtain ⟨v, v₀, v₁, hvImpl⟩ := s.sumNeLogHeight_2 M₀ dvd_rfl h hψ (e.comp (algebraMap K AlgebraicClosureCarrier))
      (fun _ => zMemAlgebraMap e) hQ Q₀ Q₁
    refine v₁ ((value v y).symm.trans ((map_eq_zero e).2 (hy v ⟨v₀, fun μ =>
      (hvImpl μ).trans (Nat.cast_le.2 ?_)⟩)))
    rw [Fintype.card_fin, framesInProof_2, add_assoc, add_assoc, add_assoc]
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
    · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
    · unfold actionInProof_2
      gcongr

end ExplicitAbelianVarieties

end
