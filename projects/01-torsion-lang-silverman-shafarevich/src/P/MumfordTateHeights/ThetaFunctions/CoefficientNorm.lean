import Mathlib
import P.MumfordTateHeights.ThetaFunctions.DualAddSubgroup
set_option autoImplicit false

noncomputable section
namespace ThetaFunctions
open Matrix Complex

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma oneIdentity_129 (z : ℤ) : eeImpl z = 1 := by
  rw [eeImpl, show 2 * (Real.pi : ℂ) * I * ((z : ℝ) : ℂ) = z * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I z

private lemma subringIdentityEqOne_2 (t : ℝ) (q : ℕ) : eeImpl t ^ q = eeImpl (q * t) := by
  rw [eeImpl, eeImpl, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma normEqExp (t : ℝ) : ‖eeImpl t‖ = 1 := by
  rw [eeImpl, show 2 * (Real.pi : ℂ) * I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

omit [DecidableEq ι] in
private lemma normIdentity_3 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    detIdentity E J (c • x) = c ^ 2 * detIdentity E J x := by
  simp only [detIdentity, subringIdentity, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

omit [DecidableEq ι] in
private lemma powEqSubring_3 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) {N : ℕ} (hN : 0 < N) (a b : ι → ℤ) :
    ∃ ζ : ℂ, ζ ^ (2 * N ^ 2) = 1 ∧ subringInProof_7 E (finrankIdentity N a) θ (finrankIdentity N b) = ζ * θ (finrankIdentity N (a + b)) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hfr : ∀ c : ι → ℤ, finrankIdentity N c = (1 / (N : ℝ)) • toSubmoduleInProof c := by
    intro c; funext i; simp only [finrankIdentity, toSubmoduleInProof, Pi.smul_apply, smul_eq_mul]; ring
  have hint : toSubmoduleInProof a ⬝ᵥ (E.map (Int.cast : ℤ → ℝ)) *ᵥ toSubmoduleInProof b = ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
    simp [toSubmoduleInProof, dotProduct, mulVec, Int.cast_sum, Int.cast_mul]
  have hom : subringIdentity E (finrankIdentity N a) (finrankIdentity N b) = (1 / (N : ℝ)) ^ 2 * ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
    rw [subringIdentity, hfr, hfr, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hint, smul_eq_mul,
      smul_eq_mul]
    ring
  refine ⟨eeImpl (subringIdentity E (finrankIdentity N a) (finrankIdentity N b) / 2), ?_, ?_⟩
  · rw [subringIdentityEqOne_2, hom, show ((2 * N ^ 2 : ℕ) : ℝ) * ((1 / (N : ℝ)) ^ 2 * ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) / 2) =
      ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) by push_cast; field_simp, oneIdentity_129]
  · rw [subringInProof_7, add_comm (finrankIdentity N b)]
    congr 2
    funext i
    simp only [finrankIdentity, Pi.add_apply]
    push_cast
    ring

omit [DecidableEq ι] in
private lemma subringLeExp_2 {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ} {η : ℝ}
    (hD : SubmoduleMvPolynomialCondition k θ η) (y x : ι → ℝ) : ‖subringInProof_7 E y θ x‖ ≤ Real.exp η := by
  rw [subringInProof_7, norm_mul, normEqExp, one_mul]
  exact hD.sup _

omit [DecidableEq ι] in
private lemma isIntegralSubring {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ}
    {η : ℝ} (hD : SubmoduleMvPolynomialCondition k θ η) {N : ℕ} (hN : 0 < N) (a b : ι → ℤ) :
    IsIntegral ℤ (subringInProof_7 E (finrankIdentity N a) θ (finrankIdentity N b)) := by
  obtain ⟨ζ, hζ, he⟩ := powEqSubring_3 E θ hN a b
  rw [he]
  refine IsIntegral.mul (IsIntegral.of_pow (n := 2 * N ^ 2) (by positivity) ?_) (hD.int N _ hN)
  rw [hζ]
  exact isIntegral_one

omit [DecidableEq ι] in
private lemma subringLeExp_4 {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ}
    {η : ℝ} (hD : SubmoduleMvPolynomialCondition k θ η) {N : ℕ} (hN : 0 < N) (σ : ℂ ≃+* ℂ) (a b : ι → ℤ) :
    ‖σ (subringInProof_7 E (finrankIdentity N a) θ (finrankIdentity N b))‖ ≤ Real.exp η := by
  obtain ⟨ζ, hζ, he⟩ := powEqSubring_3 E θ hN a b
  have h1 : ‖σ ζ‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ, map_one]) (by positivity)
  rw [he, map_mul, norm_mul, h1, one_mul]
  exact hD.conj σ N _ hN

private lemma finrankBound_102 (k K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    [IsGalois ℚ K] (hKBound : k ≤ K) (H : Subgroup (K ≃ₐ[ℚ] K))
    (hH : ∀ σ : K ≃ₐ[ℚ] K, (∀ x : K, (x : ℂ) ∈ k → σ x = x) → σ ∈ H) :
    Module.finrank ℚ K ≤ Module.finrank ℚ k * Nat.card H := by
  have := AlgEquiv.fintype ℚ K
  set k' : IntermediateField ℚ K := IntermediateField.restrict hKBound
  have hk' : Module.finrank ℚ k' = Module.finrank ℚ k :=
    (IntermediateField.restrictAlgEquiv hKBound).toLinearEquiv.finrank_eq.symm
  have hfix : k'.fixingSubgroup ≤ H := fun σ hσ =>
    hH σ fun x hx => hσ ⟨x, (IntermediateField.mem_restrict hKBound x).mpr hx⟩
  rw [← Module.finrank_mul_finrank ℚ k' K, hk', ← IsGalois.card_fixingSubgroup_eq_finrank k']
  exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hfix)

private lemma subringLeExp_3 (hA1 : submoduleMatrix_10) (hA3 : BallEncardCondition) {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ} {η : ℝ} (intermediateFieldInProof_131 : intermediateFieldInProof E J θ) (hD : SubmoduleMvPolynomialCondition k θ η)
    {r : ℕ} (Y : Fin r → ι → ℝ) (ξ : Fin r → ℂ) (p w : ι → ℝ) (hw : 0 < detIdentity E J w)
    (h0 : ∀ j : ℤ, ∑ i, ξ i * subringInProof_7 E (Y i) θ (p + (j : ℝ) • w) = 0) (t : ℝ) :
    ‖∑ i, ξ i * subringInProof_7 E (Y i) θ (p + t • w)‖ ≤
      3 * Real.exp (-1 / (90 * detIdentity E J w)) * (Real.exp η * ∑ i, ‖ξ i‖) := by
  obtain ⟨-, hTr, hsum⟩ := hA1 ι E J
  have hf : OpensDifferentiableAtToMulData E J fun x => ∑ i, ξ i * subringInProof_7 E (Y i) θ x :=
    hsum r ξ (fun i => subringInProof_7 E (Y i) θ) fun i => hTr (Y i) θ intermediateFieldInProof_131.differentiableAtGtTop
  have hβ : ∀ x, ‖∑ i, ξ i * subringInProof_7 E (Y i) θ x‖ ≤ Real.exp η * ∑ i, ‖ξ i‖ := by
    intro x
    calc ‖∑ i, ξ i * subringInProof_7 E (Y i) θ x‖ ≤ ∑ i, ‖ξ i * subringInProof_7 E (Y i) θ x‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖ξ i‖ * Real.exp η := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (subringLeExp_2 hD _ _) (norm_nonneg _)
      _ = Real.exp η * ∑ i, ‖ξ i‖ := by rw [Finset.mul_sum]; simp_rw [mul_comm]
  calc ‖∑ i, ξ i * subringInProof_7 E (Y i) θ (p + t • w)‖
      ≤ 3 * (Real.exp η * ∑ i, ‖ξ i‖) * Real.exp (-1 / (90 * detIdentity E J w)) :=
        hA3 ι E J (fun x => ∑ i, ξ i * subringInProof_7 E (Y i) θ x) _ p w hf hβ hw h0 t
    _ = _ := by ring

omit [Fintype ι] [DecidableEq ι] in
private lemma polynomialIdentityIdentity_2 (N : ℕ) (a b : ι → ℤ) : polynomialIdentity N (a + b) = polynomialIdentity N a + polynomialIdentity N b := by
  funext i; simp [polynomialIdentity]

omit [Fintype ι] [DecidableEq ι] in
private lemma polynomialIdentityIdentity_99 (N : ℕ) (z : ℤ) (a : ι → ℤ) : polynomialIdentity N (z • a) = z • polynomialIdentity N a := by
  funext i; simp [polynomialIdentity]

omit [Fintype ι] [DecidableEq ι] in
private lemma polynomialIdentityIdentity_49 (N c : ℕ) (a : ι → ℤ) : polynomialIdentity N (c • a) = c • polynomialIdentity N a := by
  funext i; simp [polynomialIdentity]

omit [Fintype ι] [DecidableEq ι] in
private lemma aevalAevalIdentity_6 (N : ℕ) [NeZero (2 * N ^ 2)] (q : ι → ZMod (2 * N ^ 2)) :
    polynomialIdentity N (fun i => ((q i).val : ℤ)) = q := by
  funext i; simp [polynomialIdentity]

theorem coefficientNormInProof_10 : submoduleMatrix_10 → BallEncardCondition → IntermediateFieldFiniteDimensional_3 → MvPolynomialAlgebraicNumbers → MatrixIntermediateFieldCondition → MatrixIntermediateFieldCondition_3 → AddSubgroupCardCondition → C2Impl := by
  intro hA1 hA3 hMap_12 hcomapImpl submoduleMatrix_60 hMap_19 frameInProof_28 ι _ _ E J θ k _ η L N' M ω y intermediateFieldInProof_131 hD hN' hL hω hValueNeZero_18 schemeInProof_20 hM
    hy hineq n
  obtain ⟨argumentInProof_22, hshift, hSpanGtWithLp⟩ := submoduleMatrix_60 ι E J θ intermediateFieldInProof_131
  obtain ⟨N, hXIdentity_2⟩ : ∃ N : ℕ, N = 2 ^ (n + 1) * M * N' := ⟨_, rfl⟩
  have hN : 0 < N := by rw [hXIdentity_2]; positivity
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨m, hMEqAdd⟩ : ∃ m : ℕ, m = 2 ^ (n + 1) * N' := ⟨_, rfl⟩
  have hEvenEqPow : Even N := ⟨2 ^ n * M * N', by rw [hXIdentity_2]; ring⟩
  have realInProof_33 : (N : ℝ) = 2 ^ (n + 1) * M * N' := by rw [hXIdentity_2]; push_cast; ring
  have hMultiplicityEqBy : (m : ℝ) = 2 ^ (n + 1) * N' := by rw [hMEqAdd]; push_cast; ring
  have naturalInProof_41 : (0 : ℝ) < M := by exact_mod_cast hM
  have hHNIdentity_4 : (0 : ℝ) < N' := by exact_mod_cast hN'
  set V : Set ℂ := Set.range (fun differentiableOnIdentity : (ι → ZMod (2 * N ^ 2)) × (ι → ZMod (2 * N ^ 2)) =>
    polynomialInProof_2 E θ N differentiableOnIdentity.1 differentiableOnIdentity.2) ∪ {eeImpl (1 / (2 * N ^ 2))} with hV
  have hFiniteDimensionalEqSubmodule : V.Finite := (Set.finite_range _).union (Set.finite_singleton _)
  have hIntervalIntegrableIdentity_2 : ∀ x ∈ V, IsIntegral ℚ x := by
    rintro x (⟨⟨a, b⟩, rfl⟩ | hx)
    · exact (isIntegralSubring (E := E) hD hN _ _).tower_top
    · rw [Set.mem_singleton_iff.mp hx]
      refine IsIntegral.of_pow (n := 2 * N ^ 2) (by positivity) ?_
      have h1 : ((2 * N ^ 2 : ℕ) : ℝ) * (1 / (2 * (N : ℝ) ^ 2)) = ((1 : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [subringIdentityEqOne_2, h1, oneIdentity_129]
      exact isIntegral_one
  obtain ⟨K, hFIdentityHcomap_2, hFIdentityHcomap, hKBound, hVK, fIdentity⟩ := hcomapImpl k V hFiniteDimensionalEqSubmodule hIntervalIntegrableIdentity_2
  have := hFIdentityHcomap_2
  have := hFIdentityHcomap
  have hToRingHomIdentity : ∀ a b, polynomialInProof_2 E θ N a b ∈ K := fun a b => hVK (Or.inl ⟨(a, b), rfl⟩)
  have hPowEqInr : eeImpl (1 / (2 * N ^ 2)) ∈ K := hVK (Or.inr rfl)
  obtain ⟨𝒢, hFIdentity_3, h𝒢⟩ := hMap_19 ι E J θ k K η N m L hToRingHomIdentity intermediateFieldInProof_131 hD hN hEvenEqPow hKBound hPowEqInr fIdentity schemeInProof_20
  let _ : DistribMulAction ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))
      (ι → ZMod (2 * N ^ 2)) := LinearEquiv.applyDistribMulAction
  let _ : DistribMulAction 𝒢 (ι → ZMod (2 * N ^ 2)) :=
    DistribMulAction.compHom _ ((MonoidHom.snd _ _).comp 𝒢.subtype)
  let redIdx : (ι → ℤ) →+ (ι → ZMod (2 * N ^ 2)) :=
    { toFun := fun a => polynomialIdentity N (m • a)
      map_zero' := by funext i; simp [polynomialIdentity]
      map_add' := fun a b => by rw [smul_add, polynomialIdentityIdentity_2] }
  let S₀ : AddSubgroup (ι → ZMod (2 * N ^ 2)) := L.map redIdx
  let w : ι → ZMod (2 * N ^ 2) := polynomialIdentity N ((2 * N') • ω)
  let Φ : (ι → ZMod (2 * N ^ 2)) → (ι → ZMod (2 * N ^ 2)) → K := fun a b => ⟨polynomialInProof_2 E θ N a b, hToRingHomIdentity a b⟩
  have hΦ : ∀ a c : ι → ℤ, (Φ (polynomialIdentity N a) (polynomialIdentity N c) : ℂ) = subringInProof_7 E (finrankIdentity N a) θ (finrankIdentity N c) :=
    fun a c => argumentInProof_22 N hN a c
  choose b hb using fun i => hSpanGtWithLp L N' (y i) hN' hL (hy i)
  let y' : Fin (2 * M ^ Fintype.card ι + 1) → ι → ZMod (2 * N ^ 2) :=
    fun i => polynomialIdentity N ((2 ^ (n + 1) * M) • b i)
  have hy' : ∀ i c, (Φ (y' i) (polynomialIdentity N c) : ℂ) = subringInProof_7 E (y i) θ (finrankIdentity N c) := by
    intro i c
    rw [hΦ, hb i]
    congr 1
    funext l
    simp only [finrankIdentity, Pi.smul_apply, nsmul_eq_mul]
    rw [realInProof_33]; push_cast; field_simp
  let ω' : ι → ℝ := (1 / M : ℝ) • toSubmoduleInProof ω
  have hScIdentity_4 : 0 < detIdentity E J ω' := by
    rw [normIdentity_3]
    refine mul_pos (by positivity) (intermediateFieldInProof_131.mNePolynomial.pos _ fun h => hValueNeZero_18 ?_)
    funext l; simpa [toSubmoduleInProof] using congr_fun h l
  let ε : ℝ := 3 * Real.exp (-1 / (90 * detIdentity E J ω'))
  have hstab : ∀ γ : 𝒢, ∀ x ∈ S₀, γ • x ∈ S₀ := by
    rintro γ x ⟨a, ha, rfl⟩
    obtain ⟨a', ha', he⟩ := (h𝒢 γ γ.2).1 a ha
    exact ⟨a', ha', he.symm⟩
  have hw : 2 ^ n • w ∈ S₀ := by
    refine ⟨ω, hω, ?_⟩
    show polynomialIdentity N (m • ω) = 2 ^ n • polynomialIdentity N ((2 * N') • ω)
    rw [polynomialIdentityIdentity_49, polynomialIdentityIdentity_49, smul_smul, hMEqAdd]
    congr 1; ring
  have hdegImpl : Module.finrank ℚ K ≤
      Module.finrank ℚ k * Nat.card ((MonoidHom.fst _ _).comp 𝒢.subtype).range := by
    refine finrankBound_102 k K hKBound _ fun σ hσ => ?_
    obtain ⟨u, hu⟩ := hFIdentity_3 σ hσ
    exact ⟨⟨(σ, u), hu⟩, rfl⟩
  have hint : ∀ a b, IsIntegral ℤ (Φ a b) := by
    intro a b
    have h := isIntegralSubring (E := E) hD hN (fun l => ((a l).val : ℤ)) (fun l => ((b l).val : ℤ))
    exact (isIntegral_algHom_iff (K.val.restrictScalars ℤ) Subtype.val_injective).mp h
  have hconj : ∀ (σ : K ≃ₐ[ℚ] K) a b, ‖(σ (Φ a b) : ℂ)‖ ≤ Real.exp η := by
    intro σ a b
    obtain ⟨σ', hσ'⟩ := fIdentity σ
    rw [← hσ']
    exact subringLeExp_4 hD hN σ' _ _
  have hMem_20 : ∀ (γ : 𝒢) a, ∃ (a' : ι → ZMod (2 * N ^ 2)) (c : ℂ), ‖c‖ = 1 ∧
      ∀ b, (((MonoidHom.fst _ _).comp 𝒢.subtype) γ (Φ a b) : ℂ) = c * Φ a' (γ • b) :=
    fun γ a => (h𝒢 γ γ.2).2 a
  have hzeroImpl : ∀ (a : Fin (2 * M ^ Fintype.card ι + 1) → ι → ZMod (2 * N ^ 2))
      (ξ : Fin (2 * M ^ Fintype.card ι + 1) → ℂ) (q : ι → ZMod (2 * N ^ 2)) (j : ℤ),
      (∀ x ∈ S₀, ∑ i, ξ i * Φ (a i) (q + x) = 0) →
        ‖∑ i, ξ i * Φ (a i) (q + j • w)‖ ≤ ε * (Real.exp η * ∑ i, ‖ξ i‖) := by
    intro a ξ q j h
    have key : ∀ c : ι → ℤ, ∑ i, ξ i * (Φ (a i) (q + polynomialIdentity N c) : ℂ) =
        ∑ i, ξ i * subringInProof_7 E (finrankIdentity N fun l => ((a i l).val : ℤ)) θ (finrankIdentity N ((fun l => ((q l).val : ℤ)) + c)) := by
      intro c
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hΦ, polynomialIdentityIdentity_2, aevalAevalIdentity_6, aevalAevalIdentity_6]
    have h0 : ∀ j' : ℤ, ∑ i, ξ i * subringInProof_7 E (finrankIdentity N fun l => ((a i l).val : ℤ)) θ
        (finrankIdentity N (fun l => ((q l).val : ℤ)) + (j' : ℝ) • ω') = 0 := by
      intro j'
      have := h (polynomialIdentity N (m • (j' • ω))) ⟨j' • ω, zsmul_mem hω j', rfl⟩
      rw [key] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      funext l
      simp only [finrankIdentity, toSubmoduleInProof, ω', Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      push_cast; simp only [realInProof_33, hMultiplicityEqBy]; field_simp
    have hbound := subringLeExp_3 hA1 hA3 intermediateFieldInProof_131 hD (fun i => finrankIdentity N fun l => ((a i l).val : ℤ)) ξ
      (finrankIdentity N fun l => ((q l).val : ℤ)) ω' hScIdentity_4 h0 ((j : ℝ) / 2 ^ n)
    have hq : q + j • w = q + polynomialIdentity N ((j * (2 * N' : ℕ)) • ω) := by
      show q + j • polynomialIdentity N ((2 * N') • ω) = _
      rw [polynomialIdentityIdentity_99, polynomialIdentityIdentity_49, ← natCast_zsmul, ← mul_smul]
    have hptImpl : finrankIdentity N ((fun l => ((q l).val : ℤ)) + (j * (2 * N' : ℕ)) • ω) =
        finrankIdentity N (fun l => ((q l).val : ℤ)) + ((j : ℝ) / 2 ^ n) • ω' := by
      funext l
      simp only [finrankIdentity, toSubmoduleInProof, ω', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; simp only [realInProof_33]; field_simp; ring
    rw [hq, key, hptImpl]
    exact hbound
  have hP : ∃ P : Finset (ι → ZMod (2 * N ^ 2)), P.card ≤ M ^ Fintype.card ι ∧ ∀ x ∈ S₀,
      ∃ p ∈ P, ∃ c : ℂ, ∀ i, (Φ (y' i) x : ℂ) = c * Φ (y' i) p := by
    obtain ⟨P₀, hFrame_93, hP₀⟩ := (frameInProof_28 ι).1 L M hM
    refine ⟨P₀.image redIdx, Finset.card_image_le.trans hFrame_93, ?_⟩
    rintro x ⟨a, ha, rfl⟩
    obtain ⟨p, hp, b', hb', rfl⟩ := hP₀ a ha
    obtain ⟨c, hc⟩ := hshift L (finrankIdentity N (m • p)) b' hb'
    refine ⟨redIdx p, Finset.mem_image_of_mem _ hp, c, fun i => ?_⟩
    show (Φ (y' i) (polynomialIdentity N (m • (p + M • b'))) : ℂ) = c * Φ (y' i) (polynomialIdentity N (m • p))
    rw [hy', hy', ← hc (y i) (hy i)]
    congr 1
    funext l
    simp only [finrankIdentity, toSubmoduleInProof, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    push_cast; simp only [realInProof_33, hMultiplicityEqBy]; field_simp
  have differentiableOnEqExp : 2 * ((2 ^ Fintype.card ι : ℕ) : ℝ) * (Module.finrank ℚ k : ℝ) *
      Real.log ((2 * ((M ^ Fintype.card ι : ℕ) : ℝ) + 1) * Real.exp η) < -Real.log ε := by
    have hs : 0 < detIdentity E J (toSubmoduleInProof ω) := by
      have h := hScIdentity_4
      rw [normIdentity_3] at h
      exact pos_of_mul_pos_right h (by positivity)
    have e1 : Real.log ((2 * ((M ^ Fintype.card ι : ℕ) : ℝ) + 1) * Real.exp η) =
        Real.log (2 * (M : ℝ) ^ Fintype.card ι + 1) + η := by
      rw [Real.log_mul (by positivity) (Real.exp_pos η).ne', Real.log_exp]
      push_cast
      ring
    have e2 : -Real.log ε = (M : ℝ) ^ 2 / (90 * detIdentity E J (toSubmoduleInProof ω)) - Real.log 3 := by
      show -Real.log (3 * Real.exp (-1 / (90 * detIdentity E J ((1 / M : ℝ) • toSubmoduleInProof ω)))) = _
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, normIdentity_3]
      field_simp
      ring
    rw [e1, e2]
    push_cast
    linarith
  have : Finite (K ≃ₐ[ℚ] K) := by
    have := AlgEquiv.fintype ℚ K
    infer_instance
  have : Finite ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2))) :=
    Finite.of_injective (fun e => (e : (ι → ZMod (2 * N ^ 2)) → ι → ZMod (2 * N ^ 2)))
      fun _ _ h => LinearEquiv.ext (congr_fun h)
  obtain ⟨ξ, hValueNeZero_17, hξ⟩ := hMap_12 K (ι → ZMod (2 * N ^ 2)) 𝒢 (ι → ZMod (2 * N ^ 2))
    ((MonoidHom.fst _ _).comp 𝒢.subtype) S₀ w n (2 ^ Fintype.card ι) (Module.finrank ℚ k)
    (M ^ Fintype.card ι) Φ (Real.exp η) ε y' hstab hw ((frameInProof_28 ι).2 N hN) hdegImpl
    (Real.one_le_exp hD.nonneg) (by positivity) hint hconj hMem_20 hzeroImpl hP differentiableOnEqExp
  refine ⟨ξ, hValueNeZero_17, fun j a ha => ?_⟩
  have h := hξ (redIdx (M • a)) ⟨M • a, nsmul_mem ha M, rfl⟩ (j * M)
  have hx : redIdx (M • a) + (j * M) • w = polynomialIdentity N (m • M • a + (j * M * (2 * N' : ℕ)) • ω) := by
    show polynomialIdentity N (m • M • a) + (j * M) • polynomialIdentity N ((2 * N') • ω) = _
    rw [polynomialIdentityIdentity_2]
    congr 1
    rw [polynomialIdentityIdentity_99, polynomialIdentityIdentity_49, ← natCast_zsmul, ← mul_smul]
  rw [hx] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hy']
  congr 2
  funext l
  simp only [finrankIdentity, toSubmoduleInProof, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
  push_cast; simp only [realInProof_33, hMultiplicityEqBy]; field_simp; ring

end ThetaFunctions
