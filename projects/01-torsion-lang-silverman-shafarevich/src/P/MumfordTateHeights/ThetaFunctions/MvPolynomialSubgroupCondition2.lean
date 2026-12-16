import Mathlib
import P.MumfordTateHeights.ThetaFunctions.DualAddSubgroup
set_option autoImplicit false

noncomputable section
namespace ThetaFunctions
open Matrix Complex

section Basic
variable {ι : Type}

private lemma singleIdentity_9 (s t : ℝ) : eeImpl (s + t) = eeImpl s * eeImpl t := by
  unfold eeImpl; rw [← Complex.exp_add]; push_cast; ring_nf

private lemma normEqExp (t : ℝ) : ‖eeImpl t‖ = 1 := by
  unfold eeImpl
  rw [Complex.norm_exp]
  simp

private lemma oneIdentity_129 (z : ℤ) : eeImpl z = 1 := by
  unfold eeImpl
  have : (2 * (Real.pi : ℂ) * I * ((z : ℝ) : ℂ)) = (z : ℂ) * (2 * Real.pi * I) := by push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

private lemma mulEqPow_43 (z : ℤ) (t : ℝ) : eeImpl (z * t) = eeImpl t ^ z := by
  unfold eeImpl
  rw [← Complex.exp_int_mul]; push_cast; ring_nf

private lemma subringIdentityIdentity_10 [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) : subringIdentity E (x + y) z = subringIdentity E x z + subringIdentity E y z := by
  simp [subringIdentity, add_dotProduct]

private lemma subringIdentityIdentity_15 [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) : subringIdentity E x (y + z) = subringIdentity E x y + subringIdentity E x z := by
  simp [subringIdentity, mulVec_add, dotProduct_add]

private lemma subringIdentityEqMul_3 [Fintype ι] (E : Matrix ι ι ℤ) (M N : ℕ) (x y : ι → ℤ) :
    subringIdentity E (finrankIdentity M x) (finrankIdentity N y) = ((x ⬝ᵥ E *ᵥ y : ℤ) : ℝ) / (M * N) := by
  simp only [subringIdentity, finrankIdentity, dotProduct, mulVec, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma finrankIdentityIdentity_3 (N : ℕ) (x y : ι → ℤ) : finrankIdentity N (x + y) = finrankIdentity N x + finrankIdentity N y := by
  ext i; simp [finrankIdentity, add_div]

private lemma finrankIdentityIdentity_22 {N n : ℕ} (hn : N = 2 * n) (hN : 0 < N) (x : ι → ℤ) :
    finrankIdentity N ((n : ℤ) • x) = finrankIdentity 2 x := by
  have hn0Impl : (n : ℝ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  ext i; simp only [finrankIdentity, Pi.smul_apply, smul_eq_mul, hn]; push_cast
  field_simp

private lemma normEqExp_9 [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}
    (hθ : intermediateFieldInProof E J θ) (p : ι → ℝ) (d : ι → ℤ) : ‖θ (p + toSubmoduleInProof d)‖ = ‖θ p‖ := by
  have h2 : ‖eeImpl (subringIdentity E (toSubmoduleInProof d) p / 2) * θ (p + toSubmoduleInProof d)‖ = ‖θ p‖ := by
    have e : eeImpl (subringIdentity E (toSubmoduleInProof d) p / 2) * θ (p + toSubmoduleInProof d) = subringInProof_7 E (toSubmoduleInProof d) θ p := rfl
    rcases hθ.mapsToIdentity d with h' | h' <;> simp [e, h']
  rwa [norm_mul, normEqExp, one_mul] at h2

private lemma finrankIdentityIdentity_19 [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}
    (hθ : intermediateFieldInProof E J θ) (a a' : ι → ℤ) (h : ∀ i, (a i : ZMod 2) = a' i) :
    ‖θ (finrankIdentity 2 a)‖ = ‖θ (finrankIdentity 2 a')‖ := by
  have hd : ∀ i, ∃ d : ℤ, a i = a' i + 2 * d := by
    intro i
    obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (a' i) (a i) 2).1 (h i).symm
    exact ⟨d, by push_cast at hd; linarith⟩
  choose d hd using hd
  have : finrankIdentity 2 a = finrankIdentity 2 a' + toSubmoduleInProof d := by
    ext i; simp only [finrankIdentity, toSubmoduleInProof, Pi.add_apply, hd i]; push_cast; ring
  rw [this, normEqExp_9 hθ]

private lemma kMembership_7 (K : IntermediateField ℚ ℂ) {N : ℕ} (hK : eeImpl (1 / (2 * N ^ 2)) ∈ K) (hN : 0 < N)
    (z : ℤ) (q : ℕ) (hq : q ∣ 2 * N ^ 2) : eeImpl (z / q) ∈ K := by
  obtain ⟨r, hr⟩ := hq
  have hq0Impl : (q : ℝ) ≠ 0 := by
    rintro h0; simp at h0; subst h0; simp at hr; omega
  have : (z : ℝ) / q = ((z * r : ℤ) : ℝ) * (1 / (2 * N ^ 2)) := by
    have hr' : (2 * (N : ℝ) ^ 2) = q * r := by exact_mod_cast hr
    rw [hr']; push_cast
    have hr0 : (r : ℝ) ≠ 0 := by
      rintro h0; rw [h0, mul_zero] at hr'; have : (0 : ℝ) < 2 * N ^ 2 := by positivity
      linarith
    field_simp
  rw [this, mulEqPow_43]
  exact zpow_mem hK _

private lemma normEqOne_42 (K : IntermediateField ℚ ℂ) (τ : K ≃ₐ[ℚ] K) (x : K) (q : ℕ) (hq : 0 < q)
    (z : ℤ) (hx : (x : ℂ) = eeImpl (z / q)) : ‖(τ x : ℂ)‖ = 1 := by
  have h1 : x ^ q = 1 := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow, hx, IntermediateField.coe_one, ← zpow_natCast, ← mulEqPow_43]
    have hq0Impl : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have : ((q : ℤ) : ℝ) * ((z : ℝ) / q) = ((z : ℤ) : ℝ) := by push_cast; field_simp
    rw [this, oneIdentity_129]
  have h2 : (τ x) ^ q = 1 := by rw [← map_pow, h1, map_one]
  apply Complex.norm_eq_one_of_pow_eq_one (n := q) _ hq.ne'
  rw [← IntermediateField.coe_pow, h2, IntermediateField.coe_one]

private lemma isUnitZMod_9 {d M : ℤ} {q : ℕ} (h : IsCoprime d M) (hq : (q : ℤ) ∣ M) :
    IsUnit (d : ZMod q) := by
  obtain ⟨x, y, hxy⟩ := h
  have h' := congrArg (Int.cast : ℤ → ZMod q) hxy
  push_cast at h'
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd M q).2 hq, mul_zero, add_zero] at h'
  exact ⟨⟨_, _, by rw [mul_comm]; exact h', h'⟩, rfl⟩

private lemma zModGt_8 [Fintype ι] (q : ℕ) (u : Matrix ι ι ℤ) (x : ι → ℤ) :
    (fun i => (((u *ᵥ x) i : ℤ) : ZMod q)) = u.map (Int.cast : ℤ → ZMod q) *ᵥ fun i => (x i : ZMod q) := by
  funext i
  exact RingHom.map_mulVec (Int.castRingHom (ZMod q)) u x i

private lemma zModEqX_8 (q : ℕ) [NeZero q] (x : ι → ZMod q) :
    (fun i => (((x i).val : ℤ) : ZMod q)) = x := by
  funext i; simp

private lemma injectiveMulVec_2 [Fintype ι] [DecidableEq ι] {q : ℕ} (U : Matrix ι ι (ZMod q))
    (hU : IsUnit U.det) : Function.Injective (U *ᵥ ·) := by
  intro x y hxy
  have := congrArg (U⁻¹ *ᵥ ·) hxy
  simpa [mulVec_mulVec, nonsing_inv_mul U hU] using this

private lemma finrankIdentityEqSubringIdentity [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {N n : ℕ}
    (hn : N = 2 * n) (hN : 0 < N) {σ' : ℂ ≃+* ℂ} {u : Matrix ι ι ℤ} {κ : ℂ} {e : ι → ℤ}
    (hc : ∀ a, σ' (θ (finrankIdentity N a)) = κ * subringInProof_7 E (finrankIdentity 2 e) θ (finrankIdentity N (u *ᵥ a))) (a : ι → ℤ) :
    σ' (θ (finrankIdentity 2 a)) = κ * eeImpl (subringIdentity E (finrankIdentity 2 e) (finrankIdentity 2 (u *ᵥ a)) / 2) * θ (finrankIdentity 2 (u *ᵥ a + e)) := by
  have h := hc ((n : ℤ) • a)
  rw [finrankIdentityIdentity_22 hn hN, mulVec_smul, finrankIdentityIdentity_22 hn hN] at h
  rw [h, subringInProof_7, finrankIdentityIdentity_3]; ring

private lemma normEqOne_33 [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : intermediateFieldInProof E J θ) (hNeInProof : ∃ a, θ (finrankIdentity 2 a) ≠ 0) {u : Matrix ι ι ℤ} {M : ℤ}
    (hcop : IsCoprime u.det M) (hM : (2 : ℤ) ∣ M) {κ : ℂ} {e : ι → ℤ}
    (hr : ∀ a, ‖θ (finrankIdentity 2 a)‖ = ‖κ‖ * ‖θ (finrankIdentity 2 (u *ᵥ a + e))‖) : ‖κ‖ = 1 := by
  set U := u.map (Int.cast : ℤ → ZMod 2)
  have hU : IsUnit U.det := by
    have := RingHom.map_det (Int.castRingHom (ZMod 2)) u
    simp only [eq_intCast] at this
    rw [show U.det = ((Int.castRingHom (ZMod 2)).mapMatrix u).det from rfl, ← this]
    exact isUnitZMod_9 hcop (by exact_mod_cast hM)
  set g : (ι → ZMod 2) → ℝ := fun x => ‖θ (finrankIdentity 2 fun i => ((x i).val : ℤ))‖
  have hg : ∀ a : ι → ℤ, g (fun i => (a i : ZMod 2)) = ‖θ (finrankIdentity 2 a)‖ := fun a =>
    finrankIdentityIdentity_19 hθ _ _ fun i => by simp
  set f : (ι → ZMod 2) → (ι → ZMod 2) := fun x => U *ᵥ x + fun i => (e i : ZMod 2)
  have hf : Function.Bijective f := by
    refine Finite.injective_iff_bijective.1 fun x y hxy => injectiveMulVec_2 U hU ?_
    simpa [f] using hxy
  have hstepImpl : ∀ x, g x = ‖κ‖ * g (f x) := by
    intro x
    have := hr fun i => ((x i).val : ℤ)
    rw [← hg (u *ᵥ _ + e)] at this
    convert this using 3
    funext i
    simp only [f, Pi.add_apply, Int.cast_add]
    rw [congrFun (zModGt_8 2 u _) i, zModEqX_8]
  have hsum : ∑ x, g x = ‖κ‖ * ∑ x, g x := by
    conv_lhs => rw [Finset.sum_congr rfl fun x _ => hstepImpl x]
    rw [← Finset.mul_sum, hf.sum_comp g]
  have hpos : 0 < ∑ x, g x := by
    obtain ⟨a, ha⟩ := hNeInProof
    refine Finset.sum_pos' (fun x _ => norm_nonneg _) ⟨fun i => (a i : ZMod 2), Finset.mem_univ _, ?_⟩
    rw [hg a]; exact norm_pos_iff.2 ha
  have : (‖κ‖ - 1) * ∑ x, g x = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

private lemma subringIdentityEqMul_5 [Fintype ι] (E : Matrix ι ι ℤ) (M N : ℕ) (x y : ι → ℤ) :
    eeImpl (subringIdentity E (finrankIdentity M x) (finrankIdentity N y) / 2) = eeImpl (((x ⬝ᵥ E *ᵥ y : ℤ) : ℝ) / ((2 * M * N : ℕ) : ℝ)) := by
  rw [subringIdentityEqMul_3]; push_cast; ring_nf

private lemma sMembership_38 {G : Type*} [Group G] [Finite G] (S : Submonoid G) {x : G}
    (hx : x ∈ S) : x⁻¹ ∈ S := by
  have h1 := orderOf_pos x
  have : x⁻¹ = x ^ (orderOf x - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', Nat.sub_add_cancel h1, pow_orderOf_eq_one]
  rw [this]; exact S.pow_mem hx _

end Basic

section Group
variable {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ)
  (k K : IntermediateField ℚ ℂ) (N m : ℕ) (L : AddSubgroup (ι → ℤ)) (hΦ : ∀ a b, polynomialInProof_2 E θ N a b ∈ K)

private def ArithmeticAbelianHeightsCondition_2 (σ : K ≃ₐ[ℚ] K) : Prop := ∀ x : K, (x : ℂ) ∈ k → σ x = x

private def ValuationCondition (γ : (K ≃ₐ[ℚ] K) × ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))) : Prop :=
  ArithmeticAbelianHeightsCondition_2 k K γ.1 ∧ (∀ a ∈ L, ∃ a' ∈ L, γ.2 (polynomialIdentity N (m • a)) = polynomialIdentity N (m • a')) ∧
  ∀ a, ∃ (a' : ι → ZMod (2 * N ^ 2)) (c : K), (∀ τ, ArithmeticAbelianHeightsCondition_2 k K τ → ‖(τ c : ℂ)‖ = 1) ∧
    ∀ b, γ.1 ⟨_, hΦ a b⟩ = c * ⟨_, hΦ a' (γ.2 b)⟩

private def submonoidZMod :
    Submonoid ((K ≃ₐ[ℚ] K) × ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))) where
  carrier := {γ | ValuationCondition E θ k K N m L hΦ γ}
  one_mem' := by
    refine ⟨fun x _ => rfl, fun a ha => ⟨a, ha, rfl⟩, fun a => ⟨a, 1, fun τ _ => by simp, fun b => ?_⟩⟩
    simp
  mul_mem' := by
    rintro ⟨σ₁, v₁⟩ ⟨σ₂, v₂⟩ ⟨hf₁, hL₁, hT₁⟩ ⟨hf₂, hL₂, hT₂⟩
    refine ⟨fun x hx => ?_, fun a ha => ?_, fun a => ?_⟩
    · simp only [Prod.fst_mul, AlgEquiv.mul_apply]
      rw [hf₂ x hx, hf₁ x hx]
    · obtain ⟨a₂, ha₂, e₂⟩ := hL₂ a ha
      obtain ⟨a₁, ha₁, e₁⟩ := hL₁ a₂ ha₂
      exact ⟨a₁, ha₁, by simp only [Prod.snd_mul, LinearEquiv.mul_apply]; rw [e₂, e₁]⟩
    · obtain ⟨a₂, c₂, hc₂, e₂⟩ := hT₂ a
      obtain ⟨a₁, c₁, hc₁, e₁⟩ := hT₁ a₂
      refine ⟨a₁, σ₁ c₂ * c₁, fun τ hτ => ?_, fun b => ?_⟩
      · have hRingHomIdentity_5 : ArithmeticAbelianHeightsCondition_2 k K (τ * σ₁) := fun x hx => by
          rw [AlgEquiv.mul_apply, hf₁ x hx, hτ x hx]
        rw [map_mul, IntermediateField.coe_mul, norm_mul, ← AlgEquiv.mul_apply, hc₂ _ hRingHomIdentity_5, hc₁ _ hτ,
          one_mul]
      · simp only [Prod.fst_mul, Prod.snd_mul, AlgEquiv.mul_apply, LinearEquiv.mul_apply]
        rw [e₂, map_mul, e₁, mul_assoc]

omit [DecidableEq ι] in
private lemma polynomialIdentityCast (u : Matrix ι ι ℤ) (x : ι → ℤ) :
    polynomialIdentity N (u *ᵥ x) = u.map (Int.cast : ℤ → ZMod (2 * N ^ 2)) *ᵥ polynomialIdentity N x :=
  zModGt_8 _ u x

private lemma jLeFinrank (h0 : addSubgroupToAffine) (h2aImpl : MatrixIntermediateFieldCondition) {J : Matrix ι ι ℝ} {η : ℝ} (hθ : intermediateFieldInProof E J θ)
    (hD : SubmoduleMvPolynomialCondition k θ η) (hN : 0 < N) (logHeightLeFinrank : Even N) (hKBound : k ≤ K) (hK : eeImpl (1 / (2 * N ^ 2)) ∈ K)
    (hlift : ∀ σ : K ≃ₐ[ℚ] K, ∃ σ' : ℂ ≃+* ℂ, ∀ x : K, σ' x = σ x)
    (hMem_20 : DualCondition E θ k (fun _ u => ∀ a ∈ L, u *ᵥ a ∈ L)) (σ : K ≃ₐ[ℚ] K) (hσ : ArithmeticAbelianHeightsCondition_2 k K σ) :
    ∃ v, ValuationCondition E θ k K N m L hΦ (σ, v) := by
  obtain ⟨n, hn⟩ : ∃ n, N = 2 * n := by obtain ⟨n, hn⟩ := logHeightLeFinrank; exact ⟨n, by omega⟩
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨σ', hσ'⟩ := hlift σ
  have hBasic : ∀ x ∈ k, σ' x = x := fun x hx => by
    rw [hσ' ⟨x, hKBound hx⟩, hσ ⟨x, hKBound hx⟩ hx]
  obtain ⟨u, hcomp, hIntegrableIdentity⟩ := hMem_20 σ' hBasic N hN
  have hcop := (h0 ι E θ σ' u N hN).2 hθ.mNePolynomial.aevalIdentity hcomp
  obtain ⟨⟨κ, e, hc1⟩, hc2Impl⟩ := hcomp
  set U : Matrix ι ι (ZMod (2 * N ^ 2)) := u.map Int.cast
  have hU : IsUnit U.det := by
    have := RingHom.map_det (Int.castRingHom (ZMod (2 * N ^ 2))) u
    simp only [eq_intCast] at this
    rw [show U.det = ((Int.castRingHom _).mapMatrix u).det from rfl, ← this]
    exact isUnitZMod_9 hcop (by push_cast; exact dvd_refl _)
  let v : (ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)) := AddEquiv.toIntLinearEquiv
    { toFun := (U *ᵥ ·), invFun := (U⁻¹ *ᵥ ·),
      left_inv := fun x => by simp [mulVec_mulVec, nonsing_inv_mul U hU],
      right_inv := fun x => by simp [mulVec_mulVec, mul_nonsing_inv U hU],
      map_add' := mulVec_add U }
  have hvImpl : ∀ b, v b = U *ᵥ b := fun _ => rfl
  have hh : ∀ a, θ (finrankIdentity 2 a) = κ * eeImpl (subringIdentity E (finrankIdentity 2 e) (finrankIdentity 2 (u *ᵥ a)) / 2) * θ (finrankIdentity 2 (u *ᵥ a + e)) :=
    fun a => by rw [← finrankIdentityEqSubringIdentity hn hN hc1, hBasic _ (hD.mem a)]
  have hκ : ‖κ‖ = 1 := by
    refine normEqOne_33 hθ hD.ne hcop (M := 2 * (N : ℤ) ^ 2) (e := e) ⟨_, rfl⟩ fun a => ?_
    conv_lhs => rw [hh a]
    rw [norm_mul, norm_mul, normEqExp, mul_one]
  have h8Impl : 2 * 2 * 2 ∣ 2 * N ^ 2 := ⟨n ^ 2, by rw [hn]; ring⟩
  have h4 : 2 * 2 * N ∣ 2 * N ^ 2 := ⟨n, by rw [hn]; ring⟩
  obtain ⟨a₀, ha₀⟩ := hD.ne
  obtain ⟨isOfFinOrderInProof_8, hSubringIdentityFinrankIdentity⟩ : ∃ z, eeImpl (subringIdentity E (finrankIdentity 2 e) (finrankIdentity 2 (u *ᵥ a₀)) / 2) = z := ⟨_, rfl⟩
  have hh₀ := hh a₀
  rw [hSubringIdentityFinrankIdentity] at hh₀
  have hXInProof_20 : isOfFinOrderInProof_8 = eeImpl (((e ⬝ᵥ E *ᵥ (u *ᵥ a₀) : ℤ) : ℝ) / ((2 * 2 * 2 : ℕ) : ℝ)) := by
    rw [← hSubringIdentityFinrankIdentity, subringIdentityEqMul_5]
  have isPrimitiveRoot_16 : isOfFinOrderInProof_8 ∈ K := by rw [hXInProof_20]; exact kMembership_7 K hK hN _ _ h8Impl
  have hNeInProof : isOfFinOrderInProof_8 * θ (finrankIdentity 2 (u *ᵥ a₀ + e)) ≠ 0 := by
    intro h0Impl; apply ha₀; rw [hh₀, mul_assoc, h0Impl, mul_zero]
  have realInProof_102 : κ ∈ K := by
    have : κ = θ (finrankIdentity 2 a₀) * (isOfFinOrderInProof_8 * θ (finrankIdentity 2 (u *ᵥ a₀ + e)))⁻¹ := by
      rw [hh₀, mul_assoc κ, mul_inv_cancel_right₀ hNeInProof]
    rw [this]
    exact mul_mem (hKBound (hD.mem a₀)) (inv_mem (mul_mem isPrimitiveRoot_16 (hKBound (hD.mem _))))
  have hNormIdentity_14 : ∀ τ : K ≃ₐ[ℚ] K, ArithmeticAbelianHeightsCondition_2 k K τ → ‖(τ ⟨κ, realInProof_102⟩ : ℂ)‖ = 1 := by
    intro τ hτ
    have hrel : (⟨θ (finrankIdentity 2 a₀), hKBound (hD.mem a₀)⟩ : K) =
        ⟨κ, realInProof_102⟩ * (⟨isOfFinOrderInProof_8, isPrimitiveRoot_16⟩ * ⟨θ (finrankIdentity 2 (u *ᵥ a₀ + e)), hKBound (hD.mem _)⟩) :=
      Subtype.ext (by simp only [IntermediateField.coe_mul]; rw [hh₀, mul_assoc])
    have := congrArg (fun x => ‖((τ x : K) : ℂ)‖) hrel
    simp only [map_mul, IntermediateField.coe_mul, norm_mul] at this
    rw [hτ ⟨θ (finrankIdentity 2 a₀), _⟩ (hD.mem a₀), hτ ⟨θ (finrankIdentity 2 (u *ᵥ a₀ + e)), _⟩ (hD.mem _),
      normEqOne_42 K τ ⟨isOfFinOrderInProof_8, isPrimitiveRoot_16⟩ 8 (by norm_num) _ hXInProof_20] at this
    have h1 : ‖θ (finrankIdentity 2 a₀)‖ = ‖θ (finrankIdentity 2 (u *ᵥ a₀ + e))‖ := by
      conv_lhs => rw [hh a₀]
      rw [norm_mul, norm_mul, normEqExp, hκ]; ring
    have h2 : ‖θ (finrankIdentity 2 (u *ᵥ a₀ + e))‖ ≠ 0 := by rw [← h1]; exact norm_ne_zero_iff.2 ha₀
    have h3 : (‖((τ ⟨κ, realInProof_102⟩ : K) : ℂ)‖ - 1) * ‖θ (finrankIdentity 2 (u *ᵥ a₀ + e))‖ = 0 := by
      linarith
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · exact absurd h h2
  refine ⟨v, hσ, fun a ha => ⟨u *ᵥ a, hIntegrableIdentity a ha, ?_⟩, fun a => ?_⟩
  · rw [hvImpl, ← polynomialIdentityCast, mulVec_smul]
  obtain ⟨x, hx⟩ : ∃ x : ι → ℤ, x = fun i => ((a i).val : ℤ) := ⟨_, rfl⟩
  have hQQ : eeImpl (subringIdentity E (finrankIdentity 2 e) (finrankIdentity N (u *ᵥ x)) / 2) =
      eeImpl (((e ⬝ᵥ E *ᵥ (u *ᵥ x) : ℤ) : ℝ) / ((2 * 2 * N : ℕ) : ℝ)) := subringIdentityEqMul_5 _ _ _ _ _
  have hSubringIdentityEqBy_5 : eeImpl (subringIdentity E (finrankIdentity 2 e) (finrankIdentity N (u *ᵥ x)) / 2) ∈ K := by
    rw [hQQ]; exact kMembership_7 K hK hN _ _ h4
  refine ⟨polynomialIdentity N (u *ᵥ x + (n : ℤ) • e), ⟨κ, realInProof_102⟩ * ⟨_, hSubringIdentityEqBy_5⟩, fun τ hτ => ?_, fun b => ?_⟩
  · rw [map_mul, IntermediateField.coe_mul, norm_mul, hNormIdentity_14 τ hτ,
      normEqOne_42 K τ _ (2 * 2 * N) (by positivity) _ hQQ, one_mul]
  obtain ⟨y, hy⟩ : ∃ y : ι → ℤ, y = fun i => ((b i).val : ℤ) := ⟨_, rfl⟩
  have hb : v b = polynomialIdentity N (u *ᵥ y) := by
    rw [hvImpl, polynomialIdentityCast, hy]; congr 1; exact (zModEqX_8 _ b).symm
  apply Subtype.ext
  simp only [IntermediateField.coe_mul]
  rw [← hσ', hb, (h2aImpl ι E J θ hθ).1 N hN]
  have L1 : σ' (θ (finrankIdentity N y + finrankIdentity N x)) = κ * subringInProof_7 E (finrankIdentity 2 e) θ (finrankIdentity N (u *ᵥ y) + finrankIdentity N (u *ᵥ x)) := by
    rw [← finrankIdentityIdentity_3, hc1, mulVec_add, finrankIdentityIdentity_3]
  have R1Impl : finrankIdentity N (u *ᵥ x + (n : ℤ) • e) = finrankIdentity N (u *ᵥ x) + finrankIdentity 2 e := by rw [finrankIdentityIdentity_3, finrankIdentityIdentity_22 hn hN]
  have hP : polynomialInProof_2 E θ N a b = eeImpl (subringIdentity E (finrankIdentity N x) (finrankIdentity N y) / 2) * θ (finrankIdentity N y + finrankIdentity N x) := by
    rw [hx, hy]; rfl
  change σ' (polynomialInProof_2 E θ N a b) = _
  rw [hP, map_mul, hc2Impl, L1, R1Impl]
  simp only [subringInProof_7, subringIdentityIdentity_10, subringIdentityIdentity_15, add_div, singleIdentity_9, add_assoc]
  ring

end Group

theorem MvPolynomialSubgroupCondition_11 : addSubgroupToAffine → MatrixIntermediateFieldCondition → MatrixIntermediateFieldCondition_3 := by
  intro h0 h2aImpl ι _ _ E J θ k K _ η N m L hΦ hθ hD hN logHeightLeFinrank hKBound hK hlift hMem_20
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  have : Finite ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2))) :=
    Finite.of_injective _ DFunLike.coe_injective
  refine ⟨{ submonoidZMod E θ k K N m L hΦ with inv_mem' := fun hx => sMembership_38 _ hx },
    fun σ hσ => jLeFinrank E θ k K N m L hΦ h0 h2aImpl hθ hD hN logHeightLeFinrank hKBound hK hlift hMem_20 σ hσ,
    fun γ hγ => ?_⟩
  obtain ⟨-, hL, hT⟩ := hγ
  refine ⟨hL, fun a => ?_⟩
  obtain ⟨a', c, hc, he⟩ := hT a
  exact ⟨a', c, by simpa using hc 1 fun _ _ => rfl, fun b => by rw [he b]; rfl⟩

end ThetaFunctions
