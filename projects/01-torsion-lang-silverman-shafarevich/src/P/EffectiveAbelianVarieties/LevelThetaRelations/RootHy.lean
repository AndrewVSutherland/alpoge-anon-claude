import P.EffectiveAbelianVarieties.LevelThetaRelations.EvalIff2
import P.EffectiveAbelianVarieties.LevelThetaRelations.OneIdentity
import P.EffectiveAbelianVarieties.LevelThetaRelations.MvPolynomial

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Arithmetic.AbelianHeights MvPolynomial

variable {g M n : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {K : Type} [Field K]

private theorem mDivisibility (hM : factorialInProof_23 g ∣ M) : 4 ∣ M :=
  ((Dvd.intro (2 ^ (g + 2) * (g + 2).factorial) (by unfold factorialInProof; ring) : 4 ∣ factorialInProof g).mul_right _).trans hM

private theorem evalIff_56 (i : K →+* ℂ) (θ : (Fin g → ℂ) → CharZeroDerivationRankGermData g M → ℂ)
    (G : MvPolynomial (CharZeroDerivationRankGermData g M) K) :
    G ∈ RingHom.ker (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) fun c z => θ z c) ↔
      ∀ z, eval₂ i (θ z) G = 0 := by
  rw [RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => Eq.congr_left ?_
  exact eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) _ _ G

private theorem evalIff_38 (i : K →+* ℂ) (G : MvPolynomial (CharZeroDerivationRankGermData g M) K) :
    G ∈ idealMvPolynomial_3 K i Ω M ↔ ∀ z, eval₂ i (expInProof_2 M Ω z) G = 0 :=
  evalIff_56 i _ G

private theorem evenIffTwoDvdDvdTrans (M₀ : M ≠ 0) (h₄ : 4 ∣ M) (h : subringMvPolynomial Ω) {i : K →+* ℂ}
    {y : CharZeroDerivationRankGermData g M → K} (hy : ArithmeticAbelianHeightsCondition i (expInProof M Ω) y) :
    IdealSpanCondition i y (expInProof M Ω) := by
  obtain ⟨κ, hκ⟩ := hy
  refine ⟨κ, ?_, hκ⟩
  rintro rfl
  refine subringMvPolynomial.valueNeZero_10 h (even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)) M₀ 0 (funext fun b => ?_)
  have value : phaseInProof_2 b * intermediateFieldInProof Ω (mvPolynomialEqAeval b) = 0 :=
    (mulIdentity_20 h.1 b).symm.trans ((congrFun hκ b).trans (zero_mul _))
  have e : intermediateFieldInProof Ω (mvPolynomialEqAeval b) = 0 := (mul_eq_zero.1 value).resolve_left (Complex.exp_ne_zero _)
  rw [ThetaCharacteristics.K.inlIdentity, algebraicIndependentEqZero, smul_zero, zero_add, e, mul_zero, Pi.zero_apply]

private theorem existsRootInfinitePlace (z : MatrixRootIntermediateFieldData g M K) (M₀ : M ≠ 0) :
    ∃ y : CharZeroDerivationRankGermData g M → K, IdealSpanCondition z.i y (expInProof M z.Ω) := by
  obtain ⟨ζ, e⟩ := z.root
  obtain ⟨κ, infinitePlaceInProof, hκ⟩ := z.addSubgroupInProof_4
  refine ⟨fun b => ζ ^ (∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)) * z.y b, κ, infinitePlaceInProof, funext fun b => ?_⟩
  have phase : z.i (ζ ^ (∑ j, (b.1 j : ℕ) * (b.2 j : ℕ))) = phaseInProof_2 b := by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, e, ← zpow_natCast, ← mulEqPow_3, phaseInProof_2]
    congr 1
    simp only [dotProduct, ofRealIdentity, mvPolynomialEqAeval]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have value : intermediateFieldInProof z.Ω (mvPolynomialEqAeval b) = κ * z.i (z.y b) := congrFun hκ b
  rw [mulIdentity_20 z.pNeEval.1, value, Pi.smul_apply, Function.comp_apply, map_mul, phase,
    smul_eq_mul, mul_left_comm]

private theorem homogeneousComponentIdentity_19 {ι : Type} (i : K →+* ℂ) (k : ℕ) (G : MvPolynomial ι K) :
    map i (homogeneousComponent k G) = homogeneousComponent k (map i G) := by
  ext d
  simp only [coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

private theorem evalIff_69 (hg : g ≠ 0) (M₀ : M ≠ 0) (h : subringMvPolynomial Ω) (i : K →+* ℂ)
    (σ : CharZeroDerivationRankGermData g M → CharZeroDerivationRankGermData g M) (ε : CharZeroDerivationRankGermData g M → ℂ)
    (G : MvPolynomial (CharZeroDerivationRankGermData g M) K) :
    (∀ z, eval₂ i (fun c => ε c * expInProof_2 M Ω z (σ c)) G = 0) ↔
      ∀ k z, eval₂ i (fun c => ε c * expInProof_2 M Ω z (σ c)) (homogeneousComponent k G) = 0 := by
  refine ⟨fun hG k z => ?_, fun hG z => ?_⟩
  · rw [← eval_map, homogeneousComponentIdentity_19]
    exact evalEqZero_87 hg M₀ h σ ε (fun z => (eval_map _ _ _).trans (hG z)) k z
  · rw [← sum_homogeneousComponent G, eval₂_sum]
    exact Finset.sum_eq_zero fun k _ => hG k z

private theorem evalIff_47 [NumberField K] {i s : K →+* ℂ} (M₀ : M ≠ 0) (hM : factorialInProof_23 g ∣ M)
    (hn : n.Coprime M) {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (hs : s ζ = ex (2 / M ^ 2) ^ n) (h : subringMvPolynomial Ω) (h' : subringMvPolynomial Ω')
    {y : CharZeroDerivationRankGermData g M → K} (hy : IdealSpanCondition i y (expInProof M Ω))
    (hy' : IdealSpanCondition s y (inlInProof_22 M n Ω' 0)) (G : MvPolynomial (CharZeroDerivationRankGermData g M) K) :
    (∀ z, eval₂ i (expInProof_2 M Ω z) G = 0) ↔ ∀ z, eval₂ s (inlInProof_22 M n Ω' z) G = 0 := by
  rcases eq_or_ne g 0 with rfl | hg
  · have one (W : Matrix (Fin 0) (Fin 0) ℂ) (z) (j : K →+* ℂ) :
        eval₂ j (expInProof_2 M W z) G = 0 ↔ eval 1 G = 0 := by
      rw [← map_eq_zero_iff j j.injective, ← coe_eval₂Hom, eval, map_eval₂Hom, RingHom.comp_id]
      simp only [Pi.one_apply, map_one, funext (oneIdentity_69 W z)]
    have twist (z) : inlInProof_22 M n Ω' z = expInProof_2 M Ω' z :=
      (funext fun c => congrArg (inlInProof_28 M Ω' z) (Subsingleton.elim _ _)).trans (divEqInvMulInlEq h' z)
    simp only [twist, one]
  · obtain ⟨σ, ε, -, -, -, twist⟩ := tNeZMod (g := g) M₀ (mDivisibility hM) hn
    have e (z) : inlInProof_22 M n Ω' z = fun c => ε c * expInProof_2 M Ω' z (σ c) := funext fun c => twist Ω' z c h'
    have left := evalIff_69 hg M₀ h i id 1 G
    have right := evalIff_69 hg M₀ h' s σ ε G
    simp only [Pi.one_apply, one_mul, id] at left
    simp only [← e] at right
    rw [left, right]
    exact forall_congr' fun k =>
      evalIff_36 M₀ hM hi hs h h' hy hy' (homogeneousComponent_isHomogeneous k G)

private theorem hMemIdeal [NumberField K] {i : K →+* ℂ} (M₀ : M ≠ 0) (hM : factorialInProof_23 g ∣ M)
    {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (h : subringMvPolynomial Ω) {y : CharZeroDerivationRankGermData g M → K}
    (hy : IdealSpanCondition i y (expInProof M Ω)) {k : ℕ} (hk : k ≠ 0) {G : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ}
    (hG : G.IsHomogeneous k) (zero : ∀ z, eval (expInProof_2 M Ω z) G = 0) :
    G ∈ Ideal.map (map i) (idealMvPolynomial_3 K i Ω M) := by
  obtain ⟨m, hm⟩ := numberFieldEqAlgebraMap
    (Nat.le_of_dvd (Nat.pos_of_ne_zero M₀) ((Dvd.intro _ rfl).trans hM)) (mDivisibility hM) hk
  obtain ⟨F, _, _, _, z, rfl, rfl, -⟩ := hm Ω h K i y (hy.imp fun _ e => e.2)
  obtain ⟨w, hw⟩ := existsRootInfinitePlace z (mul_ne_zero M₀ hk)
  obtain ⟨ξ, hξ⟩ := z.root
  obtain ⟨x, hx⟩ := inlIffEval M₀ (mDivisibility hM) hk (ξ ^ 2) w
  have square : z.i (ξ ^ 2) = ex (2 / (M * k : ℕ) ^ 2) ^ 1 := by
    rw [map_pow, hξ, ← zpow_natCast, ← mulEqPow_3, pow_one]
    congr 1
    push_cast
    ring
  have points := (hx z.i 1 z.Ω (Nat.coprime_one_left _) square h (by rw [divEqInvMulInlEq h]; exact hw)).2
  simp only [divEqInvMulInlEq h] at points
  have comap : idealMvPolynomial_3 K (z.i.comp (algebraMap K F)) z.Ω M =
      (idealMvPolynomial_3 ℂ (RingHom.id ℂ) z.Ω M).comap (map (z.i.comp (algebraMap K F))) := by
    ext P
    simp only [Ideal.mem_comap, evalIff_38, eval₂_id, eval_map]
  have := Module.Finite.of_restrictScalars_finite ℚ K F
  refine Submodule.span_induction ?_ (Ideal.zero_mem _) (fun _ _ _ _ => Ideal.add_mem _)
    (fun c P _ hP => smul_eq_C_mul P c ▸ Ideal.mul_mem_left _ _ hP)
    (gMemSubmodule_5 z.i x hG ((points G hG).1 zero))
  rintro _ ⟨H, ⟨hH, evalEqZero_6⟩, rfl⟩
  rw [comap]
  refine idealMembership_10 z.i fun s hs => ?_
  have base := (points _ (hH.map z.i)).2 fun a => by
    rw [eval_map, ← eval₂_comp, evalEqZero_6, map_zero]
  have conjugate := (evalIff_36 (n := 1) (i := z.i) (s := s) (ζ := algebraMap K F ζ)
    (y := algebraMap K F ∘ y) M₀ hM hi (by rw [pow_one, ← hi, ← hs]; rfl) h h hy
    (by rw [divEqInvMulInlEq h]; rw [← hs] at hy; exact hy) hH).1 fun v => (eval_map _ _ _).symm.trans (base v)
  simpa only [evalIff_38, eval₂_id, eval_map, divEqInvMulInlEq h] using conjugate

private theorem idealEqRingHom_4 [NumberField K] {i : K →+* ℂ} (M₀ : M ≠ 0) (hM : factorialInProof_23 g ∣ M)
    {ζ : K} (hi : i ζ = ex (2 / M ^ 2)) (h : subringMvPolynomial Ω) {y : CharZeroDerivationRankGermData g M → K}
    (hy : IdealSpanCondition i y (expInProof M Ω)) :
    Ideal.map (map i) (idealMvPolynomial_3 K i Ω M) = idealMvPolynomial_3 ℂ (RingHom.id ℂ) Ω M := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun P hP => ?_) fun G hG => ?_
  · simpa only [Ideal.mem_comap, evalIff_38, eval₂_id, eval_map] using hP
  rw [evalIff_38] at hG
  rcases eq_or_ne g 0 with rfl | hg
  · have reduce (P : MvPolynomial (CharZeroDerivationRankGermData 0 M) ℂ) :
        P - C (eval 1 P) ∈ Ideal.map (map i) (idealMvPolynomial_3 K i Ω M) := by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa only [map_add, add_sub_add_comm] using add_mem hp hq
      | mul_X p c hp =>
        have generator : map i (X c - 1) ∈ Ideal.map (map i) (idealMvPolynomial_3 K i Ω M) :=
          Ideal.mem_map_of_mem _ ((evalIff_38 _ _).2 fun z => by simp [oneIdentity_69])
        convert add_mem (Ideal.mul_mem_left _ p generator) hp using 1
        simp only [map_mul, map_sub, map_X, map_one, eval_X, Pi.one_apply]
        ring
    have value : eval 1 G = 0 := by
      rw [← hG 0, funext (oneIdentity_69 Ω 0)]
      rfl
    simpa [value] using reduce G
  · have parts := evalIff_69 hg M₀ h (RingHom.id ℂ) id 1 G
    simp only [Pi.one_apply, one_mul, id] at parts
    rw [← sum_homogeneousComponent G]
    refine sum_mem fun k _ => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · have constant := parts.1 hG 0 0
      rw [homogeneousComponent_zero, eval₂_C, RingHom.id_apply] at constant
      rw [homogeneousComponent_zero, constant, C_0]
      exact zero_mem _
    · exact hMemIdeal M₀ hM hi h hy hk (homogeneousComponent_isHomogeneous k G) (parts.1 hG k)

theorem rootHy (M₀ : M ≠ 0) (hM : factorialInProof_23 g ∣ M) : MatrixSiegelCondition_26 g M := by
  intro τ h L _ _ i y hy root
  have hy' := evenIffTwoDvdDvdTrans M₀ (mDivisibility hM) h hy
  refine ⟨?_, fun s => ?_⟩
  · obtain ⟨ζ, -, -, hi, -⟩ := fEqMonomial M₀ i i root
    exact idealEqRingHom_4 M₀ hM hi h hy'
  obtain ⟨ζ, n, hn, hi, hs⟩ := fEqMonomial M₀ i s root
  obtain ⟨W, hW, conjugate⟩ := existsInl
    (Nat.le_of_dvd (Nat.pos_of_ne_zero M₀) ((Dvd.intro _ rfl).trans hM)) (mDivisibility hM) hi hs h hy'
  obtain ⟨σ, ε, unit, -, -, twist⟩ := tNeZMod (g := g) M₀ (mDivisibility hM) hn
  have e (z) : inlInProof_22 M n W z = fun c => ε c * expInProof_2 M W z (σ c) := funext fun c => twist W z c hW
  obtain ⟨κ, infinitePlaceInProof, hκ⟩ := conjugate
  refine ⟨W, σ, ε, κ, hW, fun c => Complex.norm_eq_one_of_pow_eq_one (unit c) M₀, Ideal.ext fun G => ?_,
    (e 0).symm.trans hκ⟩
  rw [evalIff_38, evalIff_47 M₀ hM hn hi hs h hW hy' ⟨κ, infinitePlaceInProof, hκ⟩]
  simp only [e]
  exact (evalIff_56 s (fun z c => ε c * expInProof_2 M W z (σ c)) G).symm

end ExplicitAbelianVarieties
