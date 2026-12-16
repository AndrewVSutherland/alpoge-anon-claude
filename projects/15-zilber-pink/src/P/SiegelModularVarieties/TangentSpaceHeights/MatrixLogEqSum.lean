import P.SiegelModularVarieties.TangentSpaceHeights.MkDerivationMapOfNat
import P.SiegelModularVarieties.TangentSpaceHeights.ImpUnfold
import P.SiegelModularVarieties.TangentSpaceHeights.FinrankSpan
import P.MumfordTateHeights.EffectiveLieBounds.ConstLeAddRight
set_option autoImplicit false
noncomputable section
section
namespace OptimalSubvarieties.InrInlCondition
open Matrix Complex Filter Topology SiegelModularVarieties SiegelModularVarieties.ThetaGaloisAction SiegelModularVarieties.GaloisOrbitLemmas
open MvPolynomial (aeval X C)
open Real (posLog)
variable {g M : ℕ}
open MixedSiegelBounds.H (MatrixPosDefCondition_4)
theorem logBoundIdentity_8 (h4 : 4 ∣ M) (h : 0 < M) (a b c d : toLexInProof g M) (e : ∀ i, 2 ∣ (subringInProof_20 a + subringInProof_20 b + subringInProof_20 d) i + subringInProof_20 c i) :
    ∃ (n : (idealMvPowerSeries_2 g → Fin 2) → ℕ) (p : (idealMvPowerSeries_2 g → Fin 2) → Fin 4 → toLexInProof g M), (∀ η, n η ≤ 8 * M ^ 2) ∧ ∀ τ ∈ pNeEval g, ∀ z w A B,
      ∑ η, ex (1 / (8 * M ^ 2)) ^ n η * (logBound_4 M τ (p η 0) z / A * (logBound_4 M τ (p η 1) z / A)) *
        (logBound_4 M τ (p η 2) w / B * (logBound_4 M τ (p η 3) w / B)) =
      2 ^ g * (logBound_4 M τ a (z + w) * logBound_4 M τ b (z - w) * spanBound M τ c * spanBound M τ d) / (A ^ 2 * B ^ 2) := by
  obtain ⟨n, p, H⟩ := addBound_37 h4 h a b c d e
  have coreInProof_2 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have z : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    rw [powEqMul_19]; exact (congrArg ex (by push_cast; field_simp)).trans (mulEqPow 1)
  exact ⟨fun η => n η % (8 * M ^ 2), p, fun η => (Nat.mod_lt _ (by positivity)).le, by
    simpa only [← pow_eq_pow_mod _ z] using H⟩
theorem mvPolynomialInProof_772 {σ : Type} {n N : ℕ} (h : n ≤ N) (a b c : σ) : MatrixPosDefCondition_4 (N + 2) (X a ^ n * (X b * X c) : MvPolynomial σ ℚ) :=
  (((MatrixPosDefCondition_4.existsArithmeticAbelianHeights a).pow n).mul ((MatrixPosDefCondition_4.existsArithmeticAbelianHeights b).mul (MatrixPosDefCondition_4.existsArithmeticAbelianHeights c))).mono (by omega)
theorem cardGt_18 {σ H κ : Type} [Fintype H] [DecidableEq κ] {a : ℕ} {w : H → MvPolynomial σ ℚ} (hw : ∀ η, MatrixPosDefCondition_4 a (w η))
    (i j : H → κ) (y : κ → σ) (c : κ) : MatrixPosDefCondition_4 (a + 2 + Fintype.card H) (natDegreeNeEval w i j (fun e => X (y e)) c) :=
  have t : ∀ (p : Prop) [Decidable p] e, MatrixPosDefCondition_4 1 (if p then X (y e) else 0 : MvPolynomial σ ℚ) := fun p _ e => by
    split_ifs; exacts [MatrixPosDefCondition_4.existsArithmeticAbelianHeights _, MatrixPosDefCondition_4.aevalIff]
  MatrixPosDefCondition_4.mprInProof fun η _ => (hw η).mul ((t _ _).add (t _ _))
theorem matrixLogEqAeval (h4 : 4 ∣ M) (h : 0 < M) {N : ℕ} (hN : 9 ≤ N) (hg : g ≤ N) (hM : 8 * M ^ 2 ≤ N) (hI : Fintype.card (toLexInProof g M) ≤ N)
    (hH : Fintype.card (idealMvPowerSeries_2 g → Fin 2) ≤ N) (Z : Set (toLexInProof g M)) (c₀ c₁ : toLexInProof g M) :
    ∃ 𝒟 : toLexInProof g M → toLexInProof g M → MvPolynomial (Option (Fin 4 × toLexInProof g M)) ℚ, (∀ a b, MatrixPosDefCondition_4 (4 * N) (𝒟 a b)) ∧ ∀ τ ∈ pNeEval g, {c | spanBound M τ c = 0} = Z → c₀ ∉ Z →
      ∀ z v y, logBound_4 M τ c₁ z ≠ 0 → ∀ c, matrixLog_2 M τ c₁ z v c =
        ∑ b, aeval (jV M τ c₀ y fun e => logBound_4 M τ e z / logBound_4 M τ c₁ z) (𝒟 c b) * matrixLog_2 M τ c₀ 0 v b := by
  by_cases! hZImpl : ∀ τ ∈ pNeEval g, {c | spanBound M τ c = 0} ≠ Z
  · exact ⟨0, fun _ _ => MatrixPosDefCondition_4.aevalIff, fun τ a b => (hZImpl τ a b).elim⟩
  obtain ⟨τ₀, h₀, rfl⟩ := hZImpl
  choose q q1Impl q2Impl using fun c => idealInclusion h4 h h₀ (subringInProof_20 c + subringInProof_20 c₁ + subringInProof_20 c₀)
  choose n p normIff H using fun c => logBoundIdentity_8 h4 h c c₁ (q c) c₀ (q2Impl c)
  obtain ⟨n', p', hBiInProof_2, H'⟩ := logBoundIdentity_8 h4 h c₁ c₁ c₀ c₀ (evalIffAeval _ _)
  let L : _ → _ → toLexInProof g M → MvPolynomial (Option (Fin 4 × toLexInProof g M)) ℚ := fun (n : (idealMvPowerSeries_2 g → Fin 2) → ℕ) (p : _ → Fin 4 → toLexInProof g M) =>
    natDegreeNeEval (fun η => X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1)))) (p · 2) (p · 3) fun e => X (some (0, e))
  refine ⟨fun c b => C (2 ^ g)⁻¹ * (X (some (1, q c)) * L (n c) (p c) b - X (some (3, c)) * L n' p' b),
    fun c b => ((MatrixPosDefCondition_4.mulMemOfReal g).mul (((MatrixPosDefCondition_4.existsArithmeticAbelianHeights _).mul (cardGt_18 (fun η => mvPolynomialInProof_772 ((normIff c η).trans hM) _ _ _) _ _ _ b)).intermediateFieldGt
      ((MatrixPosDefCondition_4.existsArithmeticAbelianHeights _).mul (cardGt_18 (fun η => mvPolynomialInProof_772 ((hBiInProof_2 η).trans hM) _ _ _) _ _ _ b)))).mono (by omega),
    fun τ hτ e z0 z v y z1Impl c => ?_⟩
  rw [← e] at z0
  replace z0 : spanBound M τ c₀ ≠ 0 := z0
  have z2Impl : spanBound M τ (q c) ≠ 0 := fun x => q1Impl c (e.le x)
  have powMemAddSubmonoid := (subringEqSpanBound τ c₀).trans_ne z0
  have := mvPolynomialGtBit (κ := matrixIdentity_3 M c₀ τ (q c)) (κ' := 1) (hasDerivAtGtLogBound hτ v z1Impl c) (hasDerivAtGtSum_3 _ (p c · 2) (p c · 3) (hasDerivAtGtLogBound hτ v powMemAddSubmonoid))
    (hasDerivAtGtSum_3 _ (p' · 2) (p' · 3) (hasDerivAtGtLogBound hτ v powMemAddSubmonoid)) (by
      filter_upwards [valueNeZero_13 hτ v z1Impl, valueNeZero_13 hτ v powMemAddSubmonoid] with s a b
      rw [H c τ hτ z _ (logBound_4 M τ c₁ z), H' τ hτ z _ (logBound_4 M τ c₁ z), zero_add, matrixIdentity_3]
      rw [zero_add] at b
      field_simp)
  rw [H' τ hτ] at this
  simp only [zero_smul, add_zero, sub_zero, subringEqSpanBound] at this
  simp only [L, map_mul, map_sub, mvPolynomialIdentity_28, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, mul_assoc, sub_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib, map_inv₀, map_ofNat]
  refine Eq.trans ?_ (congrArg (fun t => ((2 : ℂ) ^ g)⁻¹ * ((matrixIdentity_3 M c₀ τ (q c))⁻¹ * t - _)) (this.trans (one_mul _)))
  rw [inv_mul_cancel_left₀ (show matrixIdentity_3 M c₀ τ (q c) ≠ 0 from div_ne_zero z2Impl z0)]
  erw [add_sub_cancel_right]
  field_simp
theorem logBoundNeDeriv (h4 : 4 ∣ M) (h : 0 < M) {N : ℕ} (hN : 9 ≤ N) (hg : g ≤ N) (hM : 8 * M ^ 2 ≤ N) (hI : Fintype.card (toLexInProof g M) ≤ N)
    (hH : Fintype.card (idealMvPowerSeries_2 g → Fin 2) ≤ N) (Z : Set (toLexInProof g M)) (c₀ c₁ : toLexInProof g M) :
    ∃ W : MvPolynomial (Option (Fin 4 × toLexInProof g M)) ℚ, MatrixPosDefCondition_4 (80 * N) W ∧ ∀ τ ∈ pNeEval g, {c | spanBound M τ c = 0} = Z → c₀ ∉ Z → ∀ z v, logBound_4 M τ c₁ z ≠ 0 →
      deriv (logDeriv fun s : ℂ => logBound_4 M τ c₁ (z + s • v)) 0 - deriv (logDeriv fun s : ℂ => logBound_4 M τ c₀ (0 + s • v)) 0 =
        aeval (jV M τ c₀ (matrixLog_2 M τ c₀ 0 v) fun e => logBound_4 M τ e z / logBound_4 M τ c₁ z) W := by
  obtain ⟨𝒟, derivOfComplex, hD⟩ := matrixLogEqAeval h4 h hN hg hM hI hH Z c₀ c₀
  obtain ⟨n, p, normIff, H⟩ := logBoundIdentity_8 h4 h c₁ c₁ c₀ c₀ (evalIffAeval _ _)
  let D : Option (Fin 4 × toLexInProof g M) → MvPolynomial (Option (Fin 4 × toLexInProof g M)) ℚ := fun o =>
    o.elim 0 fun i => ![0, 0, 0, ∑ b, 𝒟 i.2 b * X (some (2, b))] i.1
  let δ := MvPolynomial.mkDerivation ℚ D
  let F : _ → MvPolynomial (Option (Fin 4 × toLexInProof g M)) ℚ := fun η => X (some (3, p η 2)) * X (some (3, p η 3))
  let ρ : Option (Fin 4 × toLexInProof g M) → Option (Fin 4 × toLexInProof g M) := Option.map (Prod.map ![0, 1, 2, 0] id)
  let S : (_ → _) → MvPolynomial (Option (Fin 4 × toLexInProof g M)) ℚ := fun G =>
    ∑ η, X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1))) * MvPolynomial.rename ρ (G η)
  have c1 : Fintype.card (Option (Fin 4 × toLexInProof g M)) ≤ 5 * N := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  have s1 : ∀ o, MatrixPosDefCondition_4 (6 * N) (D o) := by
    rintro (_ | ⟨i, c⟩)
    · exact MatrixPosDefCondition_4.aevalIff
    fin_cases i
    iterate 3 exact MatrixPosDefCondition_4.aevalIff
    exact (MatrixPosDefCondition_4.mprInProof fun b _ => (derivOfComplex c b).mul (MatrixPosDefCondition_4.existsArithmeticAbelianHeights _)).mono (by rw [Finset.card_univ]; omega)
  have s2 : ∀ η, MatrixPosDefCondition_4 (12 * N) (δ (F η)) := fun η => (((MatrixPosDefCondition_4.existsArithmeticAbelianHeights _).mul (MatrixPosDefCondition_4.existsArithmeticAbelianHeights _)).aevalEqPolynomial s1).mono (by omega)
  have s3Impl : ∀ G, (∀ η, MatrixPosDefCondition_4 (35 * N) (G η)) → MatrixPosDefCondition_4 (38 * N) (S G) := fun G x =>
    (MatrixPosDefCondition_4.mprInProof fun η _ => (mvPolynomialInProof_772 ((normIff η).trans hM) _ _ _).mul ((x η).supportEqAlgebraMap ρ)).mono (by rw [Finset.card_univ]; omega)
  have s4Impl := s3Impl _ fun η => (s2 η).mono (by omega)
  have cardGt : MatrixPosDefCondition_4 2 (2 : MvPolynomial (Option (Fin 4 × toLexInProof g M)) ℚ) := by simpa using MatrixPosDefCondition_4.int (n := 2) le_rfl
  have synthInstanceCheckSynthOrder := MatrixPosDefCondition_4.mulMemOfReal (σ := Option (Fin 4 × toLexInProof g M)) (g * 2 + 1)
  rw [pow_succ', pow_mul] at synthInstanceCheckSynthOrder
  refine ⟨C (2 * (2 ^ g) ^ 2)⁻¹ * (S (fun η => δ (δ (F η))) * 2 ^ g - S (fun η => δ (F η)) * S fun η => δ (F η)),
    (synthInstanceCheckSynthOrder.mul ((((s3Impl _ fun η => ((s2 η).aevalEqPolynomial s1).mono (by omega)).mul (cardGt.pow g)).mono (by omega)).intermediateFieldGt (s4Impl.mul s4Impl))).mono
      (by omega),
    fun τ hτ e z0 z v z1Impl => ?_⟩
  have z2Impl : spanBound M τ c₀ ≠ 0 := fun x => z0 (e.le x)
  have powMemAddSubmonoid := (subringEqSpanBound τ c₀).trans_ne z2Impl
  let ξ : ℂ → _ := fun s => jV M τ c₀ (matrixLog_2 M τ c₀ 0 v) fun e => logBound_4 M τ e (0 + s • v) / logBound_4 M τ c₀ (0 + s • v)
  let Q : (_ → MvPolynomial _ ℚ) → ℂ → ℂ := fun G s => ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
    (logBound_4 M τ (p η 0) z / logBound_4 M τ c₁ z * (logBound_4 M τ (p η 1) z / logBound_4 M τ c₁ z)) * aeval (ξ s) (G η)
  have d : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ G, HasDerivAt (Q G) (Q (fun η => δ (G η)) s) s := (valueNeZero_13 hτ v powMemAddSubmonoid).mono fun s a G =>
    HasDerivAt.fun_sum fun η _ => (hasDerivAtGtAeval_2 D (by
      rintro (_ | ⟨i, c⟩)
      · exact (hasDerivAt_const s _).congr_deriv (map_zero _).symm
      fin_cases i
      iterate 3 exact (hasDerivAt_const s _).congr_deriv (map_zero _).symm
      refine (hasDerivAtGtAdd hτ v a c).congr_deriv ((hD τ hτ e z0 _ v (matrixLog_2 M τ c₀ 0 v) a c).trans (Eq.trans ?_ (map_sum _ _ _).symm))
      exact Finset.sum_congr rfl fun b _ => by rw [map_mul, MvPolynomial.aeval_X]; rfl) _).const_mul _
  have q : Q F = fun s => 2 ^ g * spanBound M τ c₀ ^ 2 / logBound_4 M τ c₁ z ^ 2 * (logBound_4 M τ c₁ (z + s • v) * logBound_4 M τ c₁ (z + -s • v)) /
      logBound_4 M τ c₀ (0 + s • v) ^ 2 := funext fun s => by
    simp only [Q, F, map_mul, MvPolynomial.aeval_X]
    refine (H τ hτ z (0 + s • v) _ (logBound_4 M τ c₀ (0 + s • v))).trans ?_
    rw [zero_add, neg_smul, sub_eq_add_neg]; ring
  have := existsAdjoinRange_2 (differentiableGtIntermediateField hτ _ z v) (differentiableGtIntermediateField hτ _ 0 v) (valueNeZero_13 hτ v z1Impl).self_of_nhds (valueNeZero_13 hτ v powMemAddSubmonoid).self_of_nhds
    (by simp [z1Impl, z2Impl]) q (d.mono fun s a => a F) (d.self_of_nhds _)
  have q0 : Q F 0 = 2 ^ g := by simp only [q, neg_zero, zero_smul, add_zero, subringEqSpanBound]; field_simp
  have r : ∀ G, aeval (jV M τ c₀ (matrixLog_2 M τ c₀ 0 v) fun e => logBound_4 M τ e z / logBound_4 M τ c₁ z) (S G) = Q G 0 := fun G => by
    simp only [S, Q, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_rename]
    refine Finset.sum_congr rfl fun η _ => congrArg (fun x => _ * aeval x (G η)) (funext ?_)
    simp only [ξ, zero_smul, add_zero, subringEqSpanBound]
    rintro (_ | ⟨i, c⟩)
    · rfl
    fin_cases i <;> rfl
  rw [q0] at this
  simp only [map_mul, map_sub, map_pow, r, MvPolynomial.aeval_C, map_inv₀, map_ofNat]
  refine mul_left_cancel₀ two_ne_zero (this.trans ?_)
  field_simp
end OptimalSubvarieties.InrInlCondition
end
section
namespace OptimalSubvarieties.InrInlCondition
open Matrix Complex Filter Topology SiegelModularVarieties SiegelModularVarieties.ThetaGaloisAction SiegelModularVarieties.GaloisOrbitLemmas
open Real (posLog)
variable {g M : ℕ}
theorem matrixLogEqSum (h4 : 4 ∣ M) (h : 0 < M) : ∀ τ ∈ pNeEval g, ∀ (k : Type) [Field k] (φ : k →+* ℂ) (c₀ c₁ : toLexInProof g M) z
    (u x : toLexInProof g M → k) (v : AbsoluteValue k ℝ) (E : ℝ) (ζ : k), φ ζ = ex (1 / (8 * M ^ 2)) → spanBound M τ c₀ ≠ 0 → logBound_4 M τ c₁ z ≠ 0 →
    (∀ c, φ (u c) = matrixIdentity_3 M c₀ τ c ∧ φ (x c) = logBound_4 M τ c z / logBound_4 M τ c₁ z ∧ v (x c) ≤ 1 ∧ v (u c) ≤ E ∧ v (u c)⁻¹ ≤ E) →
    1 ≤ E → (∀ p q, v (p + q) ≤ E * max (v p) (v q)) → v 2⁻¹ ≤ E → ∃ A : Matrix (toLexInProof g M) (toLexInProof g M) k,
      (∀ b c, v (A b c) ≤ E ^ (g + g + 7 + 2 * Fintype.card (idealMvPowerSeries_2 g → Fin 2))) ∧
      ∀ w b, matrixLog_2 M τ c₀ 0 w b = ∑ c, φ (A b c) * matrixLog_2 M τ c₁ z w c := by
  intro τ hτ k _ φ c₀ c₁ z u x v E ζ hζ z0 z1Impl hx h1 hA b2Impl
  choose hu hx powBoundCastInjective bu bi using hx
  replace b2Impl : MvPolynomialCardCondition_2 v E 1 2⁻¹ := b2Impl.trans (pow_one E).ge
  replace bu : ∀ e, MvPolynomialCardCondition_2 v E 1 (u e) := fun e => (bu e).trans (pow_one E).ge
  replace bi : ∀ e, MvPolynomialCardCondition_2 v E 1 (u e)⁻¹ := fun e => (bi e).trans (pow_one E).ge
  replace powBoundCastInjective : ∀ c, MvPolynomialCardCondition_2 v E 0 (x c) := fun c => (powBoundCastInjective c).trans (pow_zero E).ge
  have coreInProof_2 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have elimInProof_5 : ∀ n : ℕ, MvPolynomialCardCondition_2 v E 0 (ζ ^ n) := fun n => by
    rw [MvPolynomialCardCondition_2, map_pow, (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (n := 8 * M ^ 2) (by positivity)).1 (by
      rw [← map_pow, φ.injective (a₁ := ζ ^ _) (a₂ := 1) (by
        rw [map_pow, hζ, powEqMul_19, map_one]; exact (congrArg ex (by push_cast; field_simp)).trans (mulEqPow 1)), map_one]),
      one_pow, pow_zero]
  choose q q1Impl q2Impl using fun a b => idealInclusion h4 h hτ (subringInProof_20 a + subringInProof_20 b + subringInProof_20 c₀)
  choose n p H using fun a b => addBound_37 h4 h a b (q a b) c₀ (q2Impl a b)
  replace H := fun a b t => (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _).trans
    (H a b τ hτ t z (logBound_4 M τ c₁ t) (logBound_4 M τ c₁ z))
  obtain ⟨y, hy⟩ : ∃ y : toLexInProof g M → k, ∀ a, φ (y a) = 2 ^ g * logBound_4 M τ a (z + z) * spanBound M τ c₀ ^ 3 / logBound_4 M τ c₁ z ^ 4 :=
    ⟨fun a => (u (q a c₀))⁻¹ * ∑ η, ζ ^ n a c₀ η * (x (p a c₀ η 2) * x (p a c₀ η 3)) * (x (p a c₀ η 0) * x (p a c₀ η 1)),
      fun a => by
        have := q1Impl a c₀
        simp only [map_mul, map_inv₀, map_sum, map_pow, hu, hx, hζ, H, sub_self, subringEqSpanBound, matrixIdentity_3]
        field_simp⟩
  obtain ⟨n', p', D⟩ := cardInProof_30 (.trans ⟨2, rfl⟩ h4) h (a := subringInProof_20 c₁) (b := subringInProof_20 c₁) (c := subringInProof_20 c₁) (d := -subringInProof_20 c₁) (s := subringInProof_20 c₁)
    (add_neg_cancel_right _ _)
  replace D := D τ hτ z z z (-z) (-z) (by ring)
  simp only [mapNegSmulNegEq, add_neg_cancel, neg_zero, subringEqSpanBound, ← neg_add, neg_neg] at D
  replace D : ∑ η, 2⁻¹ ^ (g + g) * ζ ^ n' η * u (p' η 0) * u (p' η 2) * u (p' η 3) * y (p' η 1) = 1 := φ.injective (by
    rw [map_one, ← div_self (mul_ne_zero (pow_ne_zero g two_ne_zero) (mul_ne_zero (mul_ne_zero (mul_ne_zero z1Impl z1Impl) z1Impl) z1Impl)),
      map_sum, eq_comm, div_eq_iff (by simpa using z1Impl), Finset.sum_mul]
    refine D.trans (Finset.sum_congr rfl fun η _ => ?_)
    simp only [map_mul, map_inv₀, map_pow, map_ofNat, hu, hy, hζ, matrixIdentity_3, inv_pow, pow_add]
    field_simp)
  have : Nonempty (toLexInProof g M) := ⟨c₀⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => v (y a)
  have y0Impl : y a ≠ 0 := fun e => by
    simp [fun b => v.nonpos_iff.1 ((ha b).trans (congrArg v e).le |>.trans v.map_zero.le)] at D
  have bi' : MvPolynomialCardCondition_2 v E (1 * (g + g) + 3 + Fintype.card (idealMvPowerSeries_2 g → Fin 2)) (y a)⁻¹ := by
    rw [← one_div, ← D, Finset.sum_div]
    simp only [mul_div_assoc]
    exact MvPolynomialCardCondition_2.mprInProof h1 hA (fun η => (((((b2Impl.pow _).mul (elimInProof_5 _)).mul (bu _)).mul (bu _)).mul (bu _)).mul (m := 0)
      ((map_div₀ v _ _).trans_le ((div_le_one_of_le₀ (ha _) (v.nonneg _)).trans (pow_zero E).ge))) _
  let L : toLexInProof g M → toLexInProof g M → k := fun b =>
    natDegreeNeEval (fun η => ζ ^ n a b η * (x (p a b η 2) * x (p a b η 3))) (p a b · 0) (p a b · 1) x
  have bL : ∀ b c, MvPolynomialCardCondition_2 v E (1 + Fintype.card (idealMvPowerSeries_2 g → Fin 2)) (L b c) := fun b => MvPolynomialCardCondition_2.natDegreeNeEval h1 hA (fun η => (elimInProof_5 _).mul ((powBoundCastInjective _).mul (powBoundCastInjective _))) powBoundCastInjective _ _
  refine ⟨of fun b c => (y a)⁻¹ * ((u (q a b))⁻¹ * L b c + -((u (q a c₀))⁻¹ * u b * L c₀ c)), fun b c =>
    MvPolynomialCardCondition_2.mono h1 (bi'.mul (MvPolynomialCardCondition_2.add h1 hA (MvPolynomialCardCondition_2.mono h1 ((bi _).mul (bL b c)) (by omega)) (((bi _).mul (bu b)).mul (bL c₀ c)).existsCharZeroIsAlgClosed))
      (by omega), fun w b => ?_⟩
  have powMemAddSubmonoid := (subringEqSpanBound τ c₀).trans_ne z0
  have := mvPolynomialGtBit (κ := matrixIdentity_3 M c₀ τ (q a b)) (κ' := matrixIdentity_3 M c₀ τ (q a c₀)) (hasDerivAtGtLogBound hτ w powMemAddSubmonoid b)
    (hasDerivAtGtSum_3 _ (p a b · 0) (p a b · 1) (hasDerivAtGtLogBound hτ w z1Impl)) (hasDerivAtGtSum_3 _ (p a c₀ · 0) (p a c₀ · 1) (hasDerivAtGtLogBound hτ w z1Impl)) (by
      filter_upwards [valueNeZero_13 hτ w z1Impl, valueNeZero_13 hτ w powMemAddSubmonoid] with s c d
      rw [H a b, H a c₀, add_sub_cancel_left, zero_add, matrixIdentity_3, matrixIdentity_3]
      rw [zero_add] at d
      field_simp)
  rw [H a c₀] at this
  simp only [zero_smul, add_zero, sub_self, subringEqSpanBound, matrixIdentity_3] at this
  have y1Impl := (map_ne_zero φ).2 y0Impl
  have e : 2 ^ g * (logBound_4 M τ a (z + z) * spanBound M τ c₀ * spanBound M τ (q a c₀) * spanBound M τ c₀) / (logBound_4 M τ c₁ z ^ 2 * logBound_4 M τ c₁ z ^ 2) =
      φ (y a) * (spanBound M τ (q a c₀) / spanBound M τ c₀) := by rw [hy]; field_simp
  rw [e] at this
  simp only [L, of_apply, map_mul, map_add, map_neg, map_inv₀, mvPolynomialIdentity_28, map_pow, hu, hx, hζ, mul_assoc, add_mul, neg_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, matrixIdentity_3]
  rw [← (inv_mul_eq_iff_eq_mul₀ (div_ne_zero (q1Impl a c₀) z0)).2 this]
  have := q1Impl a b
  have := q1Impl a c₀
  field_simp
  ring
end OptimalSubvarieties.InrInlCondition
end
section
namespace OptimalSubvarieties.hNonsingInvMulIdentity
open Matrix Module Submodule
theorem valuationBound_15 : MixedSiegelBounds.H.ValuationSubringMvPolynomial_2 := by
  intro F _ k₀ ρ a α β _ _ Ω l mvPowerSeriesPderiv hallImpl hρ logHeightLeNum
  classical
  have hFinrankIdentity_8 : finrank F (span F (Set.range Ω)) = a := by
    have h := rank_eq_finrank_span_row (Matrix.of Ω)
    rw [mvPowerSeriesPderiv] at h
    exact h.symm
  have hFinrankIdentity_47 : finrank F (span F (Set.range (Sum.elim Ω l))) = ρ := by
    have h := rank_eq_finrank_span_row (Matrix.of (Sum.elim Ω l))
    rw [hallImpl] at h
    exact h.symm
  have hMulEqMulNonneg_3 : a ≤ ρ := by
    rw [← mvPowerSeriesPderiv]
    exact (Matrix.rank_le_card_width (Matrix.of Ω)).trans_eq (Fintype.card_fin ρ)
  obtain ⟨I₁, hI₁, -, hSMembershipElim_3⟩ := sMembership_20 (Sum.elim Ω l) (Set.range Sum.inl) 0
    (Fin.elim0 : Fin 0 → α ⊕ β) linearIndependent_empty_type a (by
      have h : Set.range (Sum.elim Ω l ∘ (Fin.elim0 : Fin 0 → α ⊕ β)) ∪ Sum.elim Ω l '' Set.range Sum.inl
          = Set.range Ω := by
        rw [Set.range_eq_empty, Set.empty_union, ← Set.range_comp, Sum.elim_comp_inl]
      rw [h, hFinrankIdentity_8]
      omega)
  have hSpanIdentity_9 : span F (Set.range (Sum.elim Ω l ∘ I₁)) = span F (Set.range Ω) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨b, hb⟩ := hSMembershipElim_3 j (Nat.zero_le _)
      exact subset_span ⟨b, by simp [← hb]⟩
    · rw [finrank_span_eq_card hI₁, Fintype.card_fin, hFinrankIdentity_8]
      omega
  obtain ⟨I₂, hI₂, hSMembershipElim, hSMembershipElim_2⟩ := sMembership_20 (Sum.elim Ω l) (Set.range Sum.inr) (0 + a) I₁ hI₁ (ρ - a) (by
      have hle : span F (Set.range (Sum.elim Ω l)) ≤
          span F (Set.range (Sum.elim Ω l ∘ I₁) ∪ Sum.elim Ω l '' Set.range Sum.inr) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        cases x with
        | inl b =>
          have hb : Ω b ∈ span F (Set.range (Sum.elim Ω l ∘ I₁)) := by
            rw [hSpanIdentity_9]
            exact subset_span ⟨b, rfl⟩
          exact span_mono Set.subset_union_left hb
        | inr b => exact subset_span (Or.inr ⟨Sum.inr b, ⟨b, rfl⟩, rfl⟩)
      have h := Submodule.finrank_mono hle
      rw [hFinrankIdentity_47] at h
      omega)
  have hc : ρ = 0 + a + (ρ - a) := by omega
  obtain ⟨I, hI⟩ : ∃ I : Fin ρ → α ⊕ β, ∀ j, I j = I₂ (Fin.cast hc j) := ⟨fun j => I₂ (Fin.cast hc j), fun _ => rfl⟩
  have hcc : ∀ x : Fin (0 + a + (ρ - a)), Fin.cast hc (Fin.cast hc.symm x) = x := fun x => Fin.ext rfl
  have hpat : ∀ j : Fin ρ, ((I j).isLeft = true ↔ (j : ℕ) < a) := by
    intro j
    by_cases hj : (j : ℕ) < a
    · have h : Fin.cast hc j = Fin.castAdd (ρ - a) (⟨j, by omega⟩ : Fin (0 + a)) := Fin.ext rfl
      obtain ⟨b, hb⟩ := hSMembershipElim_3 ⟨j, by omega⟩ (Nat.zero_le _)
      rw [hI, h, hSMembershipElim, ← hb]
      simp [hj]
    · obtain ⟨b, hb⟩ := hSMembershipElim_2 (Fin.cast hc j) (by simp; omega)
      rw [hI, ← hb]
      simp [hj]
  obtain ⟨M, hMdefImpl⟩ : ∃ M : Matrix (Fin ρ) (Fin ρ) F, M = Matrix.of fun j => Sum.elim Ω l (I j) := ⟨_, rfl⟩
  have mulLeAdd : ∀ j, M j = Sum.elim Ω l (I j) := by
    intro j
    rw [hMdefImpl]
    rfl
  have hdetImpl : M.det ≠ 0 := by
    have hind : LinearIndependent F (fun j => M j) := by
      have h : (fun j => M j) = (Sum.elim Ω l ∘ I₂) ∘ Fin.cast hc := by
        funext j
        simp [mulLeAdd, hI]
      rw [h]
      exact hI₂.comp _ (fun x y hxy => by simpa using hxy)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit).mp hind)).ne_zero
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdetImpl
  rcases Nat.lt_or_ge a ρ with hlt | hgeImpl
  · left
    let a₀ : Fin ρ := ⟨a, hlt⟩
    have hAevalEqZero : M *ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1) = Pi.single a₀ 1 := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    refine ⟨M⁻¹ *ᵥ Pi.single a₀ 1, ?_, ?_, ?_⟩
    · intro h0
      rw [h0, mulVec_zero] at hAevalEqZero
      have h := congrFun hAevalEqZero a₀
      simp at h
    · intro b
      have hmem : Ω b ∈ span F (Set.range (Sum.elim Ω l ∘ I₁)) := by
        rw [hSpanIdentity_9]
        exact subset_span ⟨b, rfl⟩
      refine Submodule.span_induction (p := fun w _ => w ⬝ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1) = 0) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨j, rfl⟩
        have hj : (Sum.elim Ω l ∘ I₁) j = M (Fin.cast hc.symm (Fin.castAdd (ρ - a) j)) := by
          rw [mulLeAdd, hI, hcc, hSMembershipElim]
          rfl
        rw [hj]
        show (M *ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1)) (Fin.cast hc.symm (Fin.castAdd (ρ - a) j)) = 0
        rw [hAevalEqZero]
        apply Pi.single_eq_of_ne
        intro h
        have h' := congrArg Fin.val h
        simp [a₀] at h'
        have := j.2
        omega
      · simp
      · intro x y _ _ hx hy
        rw [add_dotProduct, hx, hy, add_zero]
      · intro c x _ hx
        rw [smul_dotProduct, hx, smul_zero]
    · intro b
      rw [dotProduct_mulVec, dotProduct_single, mul_one, updateRowIdentity_5 M hdetImpl]
      have hupImpl : M.updateRow a₀ (l b) = Matrix.of fun j => Sum.elim Ω l (Function.update I a₀ (Sum.inr b) j) := by
        ext j c
        by_cases h : j = a₀
        · subst h
          simp
        · simp [Matrix.updateRow_apply, Function.update_apply, h, mulLeAdd]
      rw [hupImpl, hMdefImpl]
      apply logHeightLeNum
      intro j
      refine ⟨?_, hpat j⟩
      by_cases h : j = a₀
      · subst h
        simp [a₀]
      · rw [Function.update_of_ne h]
        exact hpat j
  · right
    have hL : ∀ j, ∃ b, I j = Sum.inl b := by
      intro j
      have h := (hpat j).mpr (by omega)
      rcases hIj : I j with b | b
      · exact ⟨b, rfl⟩
      · rw [hIj] at h
        simp at h
    choose I' hI' using hL
    have hM' : Matrix.of (fun j => Ω (I' j)) = M := by
      ext j c
      rw [mulLeAdd, hI']
      rfl
    refine ⟨M⁻¹, I', ?_, ?_⟩
    · rw [hM']
      exact mul_nonsing_inv _ hu
    · intro b j
      show (Ω b ᵥ* M⁻¹) j ∈ k₀
      rw [updateRowIdentity_5 M hdetImpl]
      have hupImpl : M.updateRow j (Ω b) = Matrix.of fun j' => Sum.elim Ω l (Function.update I j (Sum.inl b) j') := by
        ext j' c
        by_cases h : j' = j
        · subst h
          simp
        · simp [Matrix.updateRow_apply, Function.update_apply, h, mulLeAdd]
      rw [hupImpl, hMdefImpl]
      apply logHeightLeNum
      intro j'
      refine ⟨?_, hpat j'⟩
      have : (j' : ℕ) < a := by have := j'.2; omega
      simp only [this, iff_true]
      by_cases h : j' = j
      · subst h
        simp
      · rw [Function.update_of_ne h]
        exact (hpat j').mpr this
end OptimalSubvarieties.hNonsingInvMulIdentity
end
namespace MixedSiegelBounds.H
open SiegelModularVarieties OptimalSubvarieties OptimalSubvarieties.ThetaGaloisOrbits OptimalSubvarieties.InrInlCondition
open SiegelOptimalBounds (ContainsSpecialLinearImpl iteratedTower Le)
theorem sqrtBound {g M R : ℕ} (hR : ContainsSpecialLinearImpl R) (hg : g ≤ R) (hM : M ≤ R) : 80 ≤ iteratedTower 3 R ∧ g ≤ iteratedTower 3 R ∧ 8 * M ^ 2 ≤ iteratedTower 3 R ∧
    Fintype.card (toLexInProof g M) ≤ iteratedTower 3 R ∧ Fintype.card (idealMvPowerSeries_2 g → Fin 2) ≤ iteratedTower 3 R ∧ 80 * iteratedTower 3 R ≤ iteratedTower 5 R :=
  have a : 80 ≤ iteratedTower 3 R := le_trans (by norm_num) (hR.mapDomainEqDegree 3)
  have i : Le 1 R (Fintype.card (idealMvPowerSeries_2 g)) := (Le.subInProof_2 hg).cardInProof_13.cardInProof_14 (Le.subInProof_2 hg).cardInProof_13
  ⟨a, hg.trans (SiegelOptimalBounds.xBound 3 R), (Le.mul Le.ackBound ((Le.subInProof_2 hM).pow Le.ackBound) : Le 3 R _) hR, i.cardInProof_12 (Le.subInProof_2 hM).cardInProof_13 hR,
    i.cardInProof_12 (Le.cardInProof_13 Le.ackBound) hR, (Nat.mul_le_mul_right _ a).trans ((SiegelOptimalBounds.idealLeValuationBound (hR.mapDomainEqDegree 3)).trans (SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (a := 4) (by norm_num) R))⟩
theorem ackBoundSqrtBound : ContainsSpecialLinearSpanBound := fun g M R h4 h hR hg hM Z c₀ => by
  obtain ⟨a1, a2, a3, a4Impl, ackBound_2, ackBound_3⟩ := sqrtBound hR hg hM
  choose D s a using matrixLogEqAeval h4 h (le_trans (by norm_num) a1) a2 a3 a4Impl ackBound_2 Z c₀
  choose W t b using logBoundNeDeriv h4 h (le_trans (by norm_num) a1) a2 a3 a4Impl ackBound_2 Z c₀
  refine ⟨D, W, fun c => ⟨(t c).mono ackBound_3, fun x y => (s c x y).mono (by omega)⟩, fun τ p q u => ?_⟩
  unfold AffineHeightSubfieldCondition.mvPolynomialWittVector_2 derivLogDeriv hasDerivAtGtEval
  rw [wittVectorIdentity_23]
  exact fun c z v w => ⟨a c τ p q u z v 0 w, b c τ p q u z v w⟩
theorem matrixLogEqSum : ContainsSpecialLinearAbsoluteValue := fun g M R h4 h hR hg hM τ hτ k c₀ c₁ z u x v E hζ => by
  obtain ⟨a1, a2, -, -, ackBound_2, ackBound_3⟩ := sqrtBound hR hg hM
  unfold derivLogDeriv
  rw [wittVectorIdentity_23]
  exact fun p q U h2 y => (InrInlCondition.matrixLogEqSum h4 h τ hτ k (algebraMap k ℂ) c₀ c₁ z u x v E ⟨_, hζ⟩ rfl p q y U.1 U.2 h2).imp fun A w =>
    ⟨fun b c => (w.1 b c).trans (pow_le_pow_right₀ U.1 (by omega)), w.2⟩
end MixedSiegelBounds.H
