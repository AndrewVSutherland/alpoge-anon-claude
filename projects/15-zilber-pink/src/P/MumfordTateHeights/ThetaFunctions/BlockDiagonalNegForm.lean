import P.MumfordTateHeights.ThetaFunctions.CenterInvariant
import P.MumfordTateHeights.ThetaFunctions.TsumMulTsumOfSummableNormSumArrowEquivProdArrow
import P.SiegelModularVarieties.LieNormalizers.CenterInvariant

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaValueBounds.I
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.ThetaGaloisAction
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {Ω : Matrix ι ι ℤ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ carrierInProof : (ι → ℂ) → ℂ}

theorem proj (D : BaseRedAlgebraMapOnFunData Ω χ J Θ) {f : (ι → ℂ) → ℂ} (hf : f ∈ submoduleInProof_44 Ω J) (h0 : f ≠ 0) {E : ℕ} (hE : 0 < E)
    (hp : ∀ m : ι → ℤ, L Ω (zeroLocusGt (((2 * E : ℕ) : ℤ) • m)) f = f) :
    ∃ (c : ℂ) (n : (ι → Fin (2 * E)) → ℤ) (y : (ι → Fin (2 * E)) → ι → ℤ), c ≠ 0 ∧
      c • Θ = ∑ μ, ex (n μ / (2 * (2 * E : ℕ))) • L Ω (((2 * E : ℕ) : ℂ)⁻¹ • zeroLocusGt (y μ)) f := by
  set e := 2 * E with he
  have : NeZero e := ⟨by omega⟩
  have he0 : (e : ℂ) ≠ 0 := NeZero.ne _
  set M : (ι → ℤ) → ((ι → ℂ) → ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) := fun m => χ m • L Ω (zeroLocusGt m) with hM
  have hMulEqOne_2 : ∀ m m' h, M m (M m' h) = M (m + m') h := fun m m' h => by
    obtain ⟨n, hn⟩ := subringIdentityEqN Ω (addSubgroupMembership_2 m) (addSubgroupMembership_2 m')
    simp only [hM, LinearMap.smul_apply, map_smul, subringIdentityIdentity_8 D.form, smul_smul, map_add]
    congr 1
    have : ex (n / 2) * ex (n / 2) = 1 := by rw [← addEqMul, add_halves, mulEqPow]
    have h2 := D.mulEqSubringIdentity m m'
    rw [hn] at h2 ⊢
    linear_combination ex (n / 2) * h2 + χ (m + m') * this
  let lift : (ι → ZMod e) → ι → ℤ := fun μ i => (μ i).val
  let grpOver : (ι → ℤ) → ι → ZMod e := fun m i => m i
  have hlift : ∀ m μ, M m (M (lift μ) f) = M (lift (μ + grpOver m)) f := fun m μ => by
    have : ∀ i, ∃ k : ℤ, (m + lift μ) i - lift (μ + grpOver m) i = e * k := fun i => by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ e).1 ?_
      simp [lift, grpOver, add_comm]
    choose k hk using this
    have h1 : m + lift μ = lift (μ + grpOver m) + (e : ℤ) • k := by
      ext i; have := hk i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
    have h2 : M ((e : ℤ) • k) f = f := by
      have : (e : ℤ) • k = (E : ℤ) • k + (E : ℤ) • k := by rw [← add_smul, he]; congr 1; push_cast; ring
      simp only [hM, LinearMap.smul_apply, hp]; rw [this, D.addEqOne, one_smul]
    rw [hMulEqOne_2, h1, ← hMulEqOne_2, h2]
  let ψ : AddChar (ZMod e) ℂ := ZMod.stdAddChar
  let G : (ι → ZMod e) → (ι → ℂ) → ℂ := fun k => ∑ μ, ψ (k ⬝ᵥ μ) • M (lift μ) f
  have hG : ∃ k, G k ≠ 0 := by
    by_contra! hz
    have h1 : ∑ k, G k = 0 := by simp [hz]
    simp only [G] at h1
    rw [Finset.sum_comm, Finset.sum_eq_single 0] at h1
    · have : lift 0 = 0 := by ext; simp [lift]
      rw [← Finset.sum_smul] at h1
      simp [this, hM, D.oneIdentity_82, fIdentity_20, h0, NeZero.ne e] at h1
    · intro μ _ hμ
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hμ
      let Ψ : AddChar (ι → ZMod e) ℂ := ⟨fun k => ψ (k ⬝ᵥ μ), by simp, fun a b => by simp [AddChar.map_add_eq_mul]⟩
      have : ∑ k, Ψ k = 0 := AddChar.sum_eq_zero_iff_ne_zero.2 fun h => hi (by
        have : Ψ (Pi.single i 1) = 1 := by rw [h]; rfl
        refine ZMod.injective_stdAddChar ?_
        simpa [Ψ, ψ] using this)
      rw [← Finset.sum_smul]; exact smul_eq_zero_of_left this _
    · simp
  obtain ⟨k, hk⟩ := hG
  have seqInProof : ∀ m, ψ (k ⬝ᵥ grpOver m) • M m (G k) = G k := fun m => by
    simp only [G, map_sum, map_smul, hlift, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.addRight (grpOver m)) _ _ fun μ => ?_
    simp [AddChar.map_add_eq_mul, mul_comm]
  set x : ι → ℂ := matrixInProof_8 (-Ω) *ᵥ ((e : ℂ)⁻¹ • zeroLocusGt (lift k)) with hx
  have hψ : ∀ m, ψ (k ⬝ᵥ grpOver m) = ex (subringIdentity Ω (zeroLocusGt m) x) := fun m => by
    have : k ⬝ᵥ grpOver m = ((lift k ⬝ᵥ m : ℤ) : ZMod e) := by simp [dotProduct, lift, grpOver]
    rw [this, hx, D.form.evalIdentity_3, ZMod.stdAddChar_coe, ex]
    congr 1
    simp only [dotProduct, matrixMatrixEq, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, mul_div_assoc,
      Finset.sum_div]
    congr 2; ext i; field_simp
  have hGH : G k ∈ submoduleInProof_44 Ω J := Submodule.sum_mem _ fun μ _ =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (submoduleMembership_27 D.form hf _))
  obtain ⟨c, hc⟩ := D.uniq _ (submoduleMembership_27 D.form hGH x) fun m => by
    conv_rhs => rw [← seqInProof m]
    simp only [hM, LinearMap.smul_apply, map_smul, subringIdentityIdentity_8 D.form, smul_smul, hψ]
    rw [add_comm x]; congr 1
    have : ex (subringIdentity Ω (zeroLocusGt m) x) * ex (subringIdentity Ω x (zeroLocusGt m) / 2) = ex (subringIdentity Ω (zeroLocusGt m) x / 2) := by
      rw [← addEqMul]; congr 1; linear_combination (1 / 2) * D.form.specIdentity_2 x (zeroLocusGt m)
    linear_combination -this - ex (subringIdentity Ω (zeroLocusGt m) x) * ex (subringIdentity Ω x (zeroLocusGt m) / 2) * D.mulEqSubmonoid m
  have hc0 : c ≠ 0 := fun h => valueNeZero_138 x hk (by rw [hc, h, zero_smul])
  have : ∀ μ, ∃ (n : ℤ) (y : ι → ℤ), L Ω x (ψ (k ⬝ᵥ μ) • M (lift μ) f) =
      ex (n / (2 * e)) • L Ω ((e : ℂ)⁻¹ • zeroLocusGt y) f := fun μ => by
    obtain ⟨p, hp⟩ := subringIdentityEqN Ω (addSubgroupMembership_2 (lift μ)) (matrixMemAddSubgroup_2 (-Ω) (addSubgroupMembership_2 (lift k)))
    obtain ⟨ε, hε⟩ : ∃ ε : ℤ, χ (lift μ) = ex (ε / 2) := (mul_self_eq_one_iff.1 (D.mulEqSubmonoid _)).elim
      (fun h => ⟨0, by rw [h, Int.cast_zero, zero_div, ThetaGaloisAction.oneIdentity]⟩) fun h => ⟨1, by
        rw [h, ← exp_pi_mul_I, ex]; congr 1; push_cast; ring⟩
    have h1 := hψ (lift μ)
    have h2 := D.form.specIdentity_2 x (zeroLocusGt (lift μ))
    rw [show subringIdentity Ω (zeroLocusGt (lift μ)) x = (e : ℂ)⁻¹ * p by rw [hx, mulVec_smul, subringIdentityIdentity_2, hp]] at h1 h2
    rw [show grpOver (lift μ) = μ from funext fun i => by simp [grpOver, lift]] at h1
    refine ⟨p + ε * e, (-Ω) *ᵥ lift k + (e : ℤ) • lift μ, ?_⟩
    rw [map_add, matrixMatrixEq_2, Int.cast_natCast, smul_add, inv_smul_smul₀ he0, ← matrixIdentity_73, ← mulVec_smul, ← hx]
    simp only [hM, LinearMap.smul_apply, map_smul, subringIdentityIdentity_8 D.form, smul_smul, h1, hε, ← addEqMul,
      eq_neg_of_add_eq_zero_left h2]
    congr 2
    push_cast
    field_simp
    ring
  choose n y hy using this
  let q : (ι → Fin e) ≃ (ι → ZMod e) := Equiv.piCongrRight fun _ => (ZMod.finEquiv e).toEquiv
  exact ⟨c, n ∘ q, y ∘ q, hc0, by
    rw [← hc, map_sum, Finset.sum_congr rfl fun μ _ => hy μ, ← q.sum_comp]; rfl⟩

theorem topEqAlg (D₁ : BaseRedAlgebraMapOnFunData Ω χ J Θ) (D₂ : BaseRedAlgebraMapOnFunData Ω χ' J' carrierInProof) {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D)
    (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (hJImpl : matrixInProof_6 A * J = J' * matrixInProof_6 A) : ∃ s : ℂ, s ≠ 0 ∧ ∀ M : ℕ, 0 < M → ∀ c : ι → ℤ,
    ∃ (n : (ι → Fin (2 * D)) → ℤ) (x : (ι → Fin (2 * D)) → ι → ℤ), ∀ y,
      s * L Ω ((M : ℂ)⁻¹ • zeroLocusGt c) carrierInProof ((D : ℂ)⁻¹ • matrixInProof_8 A *ᵥ y) = ∑ m, ex (n m / (2 * (2 * D ^ 2 * M) ^ 2 : ℕ)) *
        L Ω (((2 * D ^ 2 * M : ℕ) : ℂ)⁻¹ • zeroLocusGt (x m)) Θ y := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := matrixIdentity_233 hD hA
  obtain ⟨i1Impl, i2Impl⟩ := fromBlocksEqNorm hF ha
  have hInrEqEval : ((D : ℂ)⁻¹ • matrixInProof_8 A) * ThetaGaloisAction.matrixInProof_12 J = ThetaGaloisAction.matrixInProof_12 J' * ((D : ℂ)⁻¹ • matrixInProof_8 A) := by
    rw [smul_mul_assoc, mul_smul_comm, ← matrixIdentity_55, ← map_mul, ← map_mul, hJImpl]
  simp only [← smul_mulVec]
  rw [show -(matrixInProof_8 Ω * ((D : ℂ)⁻¹ • matrixInProof_8 A)ᵀ * matrixInProof_8 Ω) = (D : ℂ)⁻¹ • matrixInProof_8 (-(Ω * Aᵀ * Ω)) by simp [matrixIdentity_75]] at i1Impl i2Impl
  generalize (D : ℂ)⁻¹ • matrixInProof_8 A = a, -(Ω * Aᵀ * Ω) = B at *
  have hz : ∀ m, ((D : ℂ)⁻¹ • matrixInProof_8 B) *ᵥ zeroLocusGt m = (D : ℂ)⁻¹ • zeroLocusGt (B *ᵥ m) := fun m => by rw [smul_mulVec, matrixIdentity_73]
  generalize (D : ℂ)⁻¹ • matrixInProof_8 B = b at *
  have hb : bᵀ * matrixInProof_8 Ω * b = matrixInProof_8 Ω := by
    conv_lhs => rw [← ha, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, i2Impl]
    simp
  obtain ⟨s, n, x, s0, e⟩ := proj D₂ (submoduleMembership_38 hb (by
    linear_combination (norm := noncomm_ring) i1Impl * (ThetaGaloisAction.matrixInProof_12 J * b) - b * hInrEqEval * b - b * ThetaGaloisAction.matrixInProof_12 J' * i2Impl) D₁.differentiableAtGtTop)
    (fun h => D₁.ne (funext fun y => by simpa [i1Impl] using congrFun h (a *ᵥ y))) hD fun m => funext fun y => by
      rw [mulVecAddStarIdentityGt hb, hz, mulVec_smul, matrixMatrixEq_2, smul_smul, show (D : ℂ)⁻¹ * ((2 * D : ℕ) : ℤ) = 2 by
        push_cast; field_simp, two_smul, ← map_add, D₁.law, D₁.addEqOne, one_smul]
  refine ⟨s, s0, fun M hM c => ?_⟩
  have M0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  choose p hp using fun m => subringIdentityEqN Ω (addSubgroupMembership_2 c) (addSubgroupMembership_2 (x m))
  refine ⟨fun m => 2 * D ^ 3 * M * (n m * M + p m), fun m => B *ᵥ ((2 * D : ℤ) • c + (M : ℤ) • x m), fun y => ?_⟩
  have := congrFun (congrArg (L Ω ((M : ℂ)⁻¹ • zeroLocusGt c)) e) (a *ᵥ y)
  simp only [map_smul, map_sum, subringIdentityIdentity_8 hF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVecAddStarIdentityGt hb, mulVec_mulVec, i1Impl,
    one_mulVec, subringIdentityIdentity, subringIdentityIdentity_2, hp, ← mul_assoc, ← addEqMul, mulVec_add, mulVec_smul, hz] at this
  refine this.trans (Finset.sum_congr rfl fun m _ => ?_)
  congr 3
  · push_cast
    field_simp
  · simp only [mulVec_add, mulVec_smul, map_add, matrixMatrixEq_2, smul_add, smul_smul]
    push_cast
    congr 3 <;> field_simp

theorem mulVecDotProductEq_17 {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × κ → R) (i j) :
    (valuationLePow κ A *ᵥ x) (i, j) = (A *ᵥ fun i => x (i, j)) i := by
  simp [valuationLePow, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

theorem subringIdentityIdentity_13 (x y : ι × κ → ℂ) : subringIdentity (valuationLePow κ Ω) x y = ∑ j, subringIdentity Ω (fun i => x (i, j)) fun i => y (i, j) := by
  rw [subringIdentity, show matrixInProof_8 (valuationLePow κ Ω) = valuationLePow κ (matrixInProof_8 Ω) from blockDiagonal_map _ _ (map_zero _), dotProduct,
    Fintype.sum_prod_type_right]
  simp only [mulVecDotProductEq_17]
  rfl

theorem rangeLePow (c : ℂ) (x y : ι × κ → ℂ) :
    ex (c * subringIdentity (valuationLePow κ Ω) x y) = ∏ j, ex (c * subringIdentity Ω (fun i => x (i, j)) fun i => y (i, j)) := by
  simp only [ex, subringIdentityIdentity_13, Finset.mul_sum, exp_sum]

theorem prodIdentity_124 (x y : ι × κ → ℂ) : L (valuationLePow κ Ω) x (fun y => ∏ j, Θ fun i => y (i, j)) y =
    ∏ j, L Ω (fun i => x (i, j)) Θ fun i => y (i, j) := by
  simp only [ThetaGaloisAction.subringIdentityIdentity_4, div_eq_inv_mul, ← neg_mul_comm, rangeLePow, Finset.prod_mul_distrib]
  rfl

theorem pow (D : BaseRedAlgebraMapOnFunData Ω χ J Θ) : BaseRedAlgebraMapOnFunData (valuationLePow κ Ω) (fun m => ∏ j, χ fun i => m (i, j)) (valuationLePow κ J)
    fun y => ∏ j, Θ fun i => y (i, j) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  have sq : ∀ {R : Type} [CommRing R] {A : Matrix ι ι R}, A * A = -1 → valuationLePow κ A * valuationLePow κ A = -1 := fun h => by
    rw [valuationLePow, ← blockDiagonal_mul, h, ← blockDiagonal_one, ← blockDiagonal_neg]; rfl
  have mulEqDiagonal_2 : ∀ v : ι × κ → ℂ, ThetaGaloisAction.matrixInProof_12 (valuationLePow κ J) *ᵥ v = I • v ↔ ∀ j, (ThetaGaloisAction.matrixInProof_12 J *ᵥ fun i => v (i, j)) = I • fun i => v (i, j) :=
    fun v => by
      rw [show ThetaGaloisAction.matrixInProof_12 (valuationLePow κ J) = valuationLePow κ (ThetaGaloisAction.matrixInProof_12 J) from blockDiagonal_map _ _ (map_zero _), funext_iff, Prod.forall,
        forall_comm]
      simp only [mulVecDotProductEq_17, funext_iff, Pi.smul_apply]
  refine ⟨⟨by rw [valuationLePow, blockDiagonal_transpose, ← blockDiagonal_neg, D.form.equivPerm_3]; rfl, sq D.form.sq⟩, sq D.sq, ?_,
    fun m => by simp only [← Finset.prod_mul_distrib, D.mulEqSubmonoid, Finset.prod_const_one], ⟨?_, fun v hvImpl y => ?_⟩,
    fun m => funext fun y => ?_, Function.ne_iff.2 ⟨fun p => y₀ p.1, Finset.prod_ne_zero_iff.2 fun _ _ => hy⟩,
    fun f hf hl => ?_⟩
  · rw [show matrixInProof_6 (valuationLePow κ Ω) = valuationLePow κ (matrixInProof_6 Ω) from blockDiagonal_map _ _ (map_zero _), valuationLePow, valuationLePow, blockDiagonal_transpose,
      ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_add, ← blockDiagonal_zero]
    exact congrArg _ (funext fun _ => D.sp)
  · have := fun j : κ => D.differentiableAtGtTop.1.comp (LinearMap.funLeft ℂ ℂ fun i => (i, j)) 0
    simp only [add_zero] at this
    exact ⟨continuous_finsetProd _ fun j _ => (this j).1, fun p q =>
      Differentiable.fun_finsetProd fun j _ => (this j).2 p q⟩
  · simp only [div_eq_inv_mul, ← neg_mul_comm, rangeLePow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (D.differentiableAtGtTop.2 _ ((mulEqDiagonal_2 v).1 hvImpl j) fun i => y (i, j)).trans (by
      rw [neg_div, div_eq_inv_mul, ← neg_mul])
  · rw [prodIdentity_124, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => congrFun (D.law fun i => m (i, j)) _
  have h1 : ∀ j (z : ι × κ → ℂ), ∃ c : ℂ, (fun y => f fun p => if p.2 = j then y p.1 else z p) = c • Θ := fun j z => by
    have o : ∀ v y : ι → ℂ, subringIdentity (valuationLePow κ Ω) (fun p => if p.2 = j then v p.1 else 0)
        (fun p => if p.2 = j then y p.1 else z p) = subringIdentity Ω v y := fun v y => by
      rw [subringIdentityIdentity_13, Finset.sum_eq_single j (fun l _ h => by simp only [if_neg h]; exact subringIdentityEqZero _ _) (by simp)]
      simp
    have a : ∀ v y : ι → ℂ, (fun p : ι × κ => if p.2 = j then (y + v) p.1 else z p) =
        (fun p => if p.2 = j then y p.1 else z p) + fun p => if p.2 = j then v p.1 else 0 := fun v y =>
      funext fun p => by simp only [Pi.add_apply]; split_ifs <;> simp
    refine D.uniq _ ⟨?_, fun v hvImpl y => ?_⟩ fun m => subringIdentityIff.2 fun y => ?_
    · convert hf.1.comp (LinearMap.pi fun p : ι × κ => if p.2 = j then LinearMap.proj p.1 else 0)
        (fun p => if p.2 = j then 0 else z p) using 3
      ext p
      simp only [Pi.add_apply, LinearMap.pi_apply]
      split_ifs <;> simp
    · simp only [a, ← o]
      refine hf.2 _ ((mulEqDiagonal_2 _).2 fun l => ?_) _
      by_cases h : l = j
      · simpa only [if_pos h] using hvImpl
      · simp only [if_neg h]
        exact (mulVec_zero _).trans (smul_zero _).symm
    · have := subringIdentityIff.1 (hl fun p => if p.2 = j then m p.1 else 0) fun p => if p.2 = j then y p.1 else z p
      rw [show zeroLocusGt (fun p : ι × κ => if p.2 = j then m p.1 else 0) = fun p => if p.2 = j then zeroLocusGt m p.1 else 0 from
        funext fun p => by simp [matrixMatrixEq], o, ← a, Finset.prod_eq_single j (fun l _ h => by
          simp only [if_neg h]; exact D.oneIdentity_82) (by simp)] at this
      simpa only [if_true] using this
  have h2 : ∀ (s : Finset κ) z, f z * Θ y₀ ^ s.card =
      (∏ j ∈ s, Θ fun i => z (i, j)) * f fun p => if p.2 ∈ s then y₀ p.1 else z p := fun s z => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      obtain ⟨c, hc⟩ := h1 j fun p => if p.2 ∈ s then y₀ p.1 else z p
      have e1 : (f fun p => if p.2 ∈ s then y₀ p.1 else z p) = c * Θ fun i => z (i, j) :=
        (congrArg f (funext fun p => by
          by_cases h : p.2 = j
          · subst h; simp [hj]
          · simp [h])).trans (congrFun hc _)
      have e2 : (f fun p => if p.2 ∈ insert j s then y₀ p.1 else z p) = c * Θ y₀ :=
        (congrArg f (funext fun p => by by_cases h : p.2 = j <;> simp [h])).trans (congrFun hc _)
      rw [Finset.card_insert_of_notMem hj, Finset.prod_insert hj, pow_succ, ← mul_assoc, ih, e1, e2]
      ring
  exact ⟨(f fun p => y₀ p.1) / Θ y₀ ^ Fintype.card κ, funext fun z => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hy), mul_comm _ (∏ _, _)]
    simpa using h2 Finset.univ z⟩

theorem trdegIdentity {g : ℕ} (τ : Pt g) (N : ℕ) (a : idealMvPowerSeries_2 g → ℤ) (y : idealMvPowerSeries_2 g → ℝ) :
    ThetaFunctions.subringInProof_7 (-Matrix.J (Fin g) ℤ) (ThetaFunctions.finrankIdentity N a) (MumfordTateBounds.intermediateFieldInProof_9 τ) y =
      L (Matrix.J (Fin g) ℤ) ((N : ℂ)⁻¹ • zeroLocusGt a) (intermediateFieldInProof_2 τ) (fderivEqZero y) := by
  rw [ThetaFunctions.subringInProof_7, ThetaGaloisAction.subringIdentityIdentity_4, MumfordTateBounds.intermediateFieldIdentity_9, show (N : ℂ)⁻¹ • zeroLocusGt a = fderivEqZero (ThetaFunctions.finrankIdentity N a) from funext fun i => by
    simp [fderivEqZero, ThetaFunctions.finrankIdentity, matrixMatrixEq, div_eq_inv_mul], show fderivEqZero (y + ThetaFunctions.finrankIdentity N a) = fderivEqZero y + fderivEqZero (ThetaFunctions.finrankIdentity N a) from
      funext fun i => ofReal_add _ _, ThetaFunctions.eeImpl, ex]
  generalize Matrix.J (Fin g) ℤ = E
  congr 3
  simp [ThetaFunctions.subringIdentity, subringIdentity, dotProduct, mulVec, fderivEqZero, matrixIdentity_70, -Fintype.sum_sum_type]

theorem qDvdPull (A : Matrix ι ι ℤ) (D : ℕ) (y : ι → ℝ) :
    fderivEqZero ((D : ℝ)⁻¹ • ThetaFunctions.matrixInProof_4 (ThetaFunctions.isAlgebraicIff A) *ᵥ y) = (D : ℂ)⁻¹ • matrixInProof_8 A *ᵥ fderivEqZero y := funext fun i => by
  simp [fderivEqZero, ThetaFunctions.matrixInProof_4, ThetaFunctions.isAlgebraicIff, mulVec, dotProduct, matrixIdentity_70]

theorem grpOverEqSpan (l1 : coefficientNormImpl) : OnePointCenterInvariantCondition := by
  have q : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ), ThetaFunctions.matrixInProof_4 (ThetaFunctions.isAlgebraicIff A) = matrixInProof_6 A := fun A =>
    Matrix.ext fun i j => Rat.cast_intCast _
  refine ⟨fun g A D hD hA τ hτ τ' hτ' hJImpl => ?_, fun g τ hτ κ _ _ A D ⟨hD, hA, hJImpl⟩ => ?_⟩
  · obtain ⟨s, s0, H⟩ := topEqAlg (subgroupGtArithmeticAction l1 hτ) (subgroupGtArithmeticAction l1 hτ') hD hA (q A ▸ hJImpl)
    obtain ⟨n, x, e⟩ := H 1 one_pos 0
    refine ⟨s, n, x, s0, fun y => ?_⟩
    have := e (fderivEqZero y)
    rw [map_zero, smul_zero, fIdentity_20, ← qDvdPull, ← MumfordTateBounds.intermediateFieldIdentity_9, mul_one] at this
    refine this.trans (Finset.sum_congr rfl fun m _ => ?_)
    rw [trdegIdentity, OptimalSubvarieties.eeImpl, ex]
    congr 4
    push_cast
    ring
  · have n : ∀ {R : Type} [CommRing R] (X : matrixSymplecticGroup g R), valuationLePow κ (-X) = -valuationLePow κ X := fun X => blockDiagonal_neg fun _ => X
    replace hJImpl : valuationLePow κ (-ofRealIdentity τ) * _ = _ * valuationLePow κ (-ofRealIdentity τ) := hJImpl
    rw [n, mul_neg, neg_mul, smul_neg, neg_inj] at hA
    rw [n, mul_neg, neg_mul, neg_inj, q] at hJImpl
    obtain ⟨s, s0, H⟩ := topEqAlg (pow (subgroupGtArithmeticAction l1 hτ)) (pow (subgroupGtArithmeticAction l1 hτ)) hD hA hJImpl.symm
    refine ⟨s, s0, fun M hM c => ?_⟩
    obtain ⟨n, x, e⟩ := H M hM c
    refine ⟨fun m => ex (n m / (2 * (2 * D ^ 2 * M) ^ 2 : ℕ)), x, fun m => by
      rw [← zpow_natCast, ← powEqMul_4, Int.cast_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by positivity)),
        mulEqPow], fun y => ?_⟩
    have := e (fderivEqZero y)
    simp only [← qDvdPull, prodIdentity_124] at this
    simp only [trdegIdentity]
    exact this

end OptimalSubvarieties.ThetaValueBounds.I
