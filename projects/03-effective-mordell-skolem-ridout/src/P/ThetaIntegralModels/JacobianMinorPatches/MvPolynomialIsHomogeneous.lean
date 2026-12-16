module
public import P.ThetaIntegralModels.JacobianMinorPatches.BasisDerivationCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open MvPolynomial

private theorem isHomogeneousEqPow_6 {R K σ : Type} [CommRing R] [CommRing K]
    [Algebra R K] {x : σ → Kˣ} {c : σ} {v : K} (hvImpl : v ∈ subalgebraInProof_24 R x c) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∃ H : MvPolynomial σ R,
      H.IsHomogeneous N ∧ aeval (fun a => (x a : K)) H = (x c : K) ^ N * v := by
  induction hvImpl using Algebra.adjoin_induction with
  | mem v hvImpl =>
    obtain ⟨a, rfl⟩ := hvImpl
    refine ⟨1, fun N hN => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    refine ⟨X a * X c ^ k, (isHomogeneous_X R a).mul (isHomogeneous_X_pow c k), ?_⟩
    have h := (x c).mul_inv
    simp only [map_mul, map_pow, aeval_X, Units.val_mul]
    linear_combination (-((x a : K) * (x c : K) ^ k)) * h
  | algebraMap r =>
    refine ⟨0, fun N _ => ⟨C r * X c ^ N, isHomogeneous_C_mul_X_pow r c N, ?_⟩⟩
    rw [map_mul, map_pow, aeval_X, aeval_C, mul_comm]
  | add u w _ _ hu hw =>
    obtain ⟨N₁, h₁⟩ := hu
    obtain ⟨N₂, h₂⟩ := hw
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    obtain ⟨H₁, hH₁, e₁⟩ := h₁ N (le_of_max_le_left hN)
    obtain ⟨H₂, hH₂, e₂⟩ := h₂ N (le_of_max_le_right hN)
    exact ⟨H₁ + H₂, hH₁.add hH₂, by rw [map_add, e₁, e₂, mul_add]⟩
  | mul u w _ _ hu hw =>
    obtain ⟨N₁, h₁⟩ := hu
    obtain ⟨N₂, h₂⟩ := hw
    refine ⟨N₁ + N₂, fun N hN => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    obtain ⟨H₁, hH₁, e₁⟩ := h₁ N₁ le_rfl
    obtain ⟨H₂, hH₂, e₂⟩ := h₂ (N₂ + k) (Nat.le_add_right _ _)
    refine ⟨H₁ * H₂, by simpa only [add_assoc] using hH₁.mul hH₂, ?_⟩
    rw [map_mul, e₁, e₂]
    ring

private theorem linearMapIdentity_20 {R A C : Type} [CommRing R] [CommRing A] [Algebra R A]
    [LinearOrder C] (t : C → A) (J : Finset C) :
    UniformCechExactness.endInProof_7 (fun c => LinearMap.mulLeft R (t c)) J =
      LinearMap.mulLeft R (((J.sort (· ≤ ·)).map t).prod) := by
  rw [UniformCechExactness.endInProof_7]
  induction J.sort (· ≤ ·) with
  | nil => simp [Module.End.one_eq_id]
  | cons a l ih => simp [ih, LinearMap.mulLeft_mul, Module.End.mul_eq_comp]

theorem mvPolynomialIsHomogeneous_32 : LinearOrderIdealCondition_3 := by
  classical
  intro R K ι _ _ _ _ _ _ 𝔞 x m hx hV z hz
  choose N₀ hN₀ using fun c => isHomogeneousEqPow_6 (hz c)
  set N := ∑ c, N₀ c
  have hG : ∀ c, ∃ H : MvPolynomial ι R,
      H.IsHomogeneous (m + N) ∧ aeval (fun a => (x a : K)) H = (x c : K) ^ N * z := by
    intro c
    obtain ⟨H, hH, e⟩ := hN₀ c (m + N)
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans
        (Nat.le_add_left _ _))
    refine ⟨H, hH, e.trans ?_⟩
    have h : ((x c : K) * ((x c)⁻¹ : Kˣ)) ^ m = 1 := by rw [Units.mul_inv, one_pow]
    linear_combination ((x c : K) ^ N * z) * h
  choose G hCoeffEqBy hEvalNeZero using hG
  let ev : MvPolynomial ι R ⧸ 𝔞 →+* K :=
    Ideal.Quotient.lift 𝔞 (aeval fun a => (x a : K)).toRingHom hx.aeval_eq_zero
  have subringInProof_273 (p : MvPolynomial ι R) : ev (Ideal.Quotient.mk 𝔞 p) = aeval (fun a => (x a : K)) p :=
    Ideal.Quotient.lift_mk _ _ _
  let mvPolynomialInProof_1042 : Finset ι → MvPolynomial ι R := fun I => ∑ a ∈ I, G a
  have hIsHomogeneousIdentity_10 (I : Finset ι) : (mvPolynomialInProof_1042 I).IsHomogeneous (m + N) :=
    IsHomogeneous.sum _ _ _ fun a _ => hCoeffEqBy a
  have hmem : ∀ I : Finset ι, I.card = 1 → Ideal.Quotient.mk 𝔞 (mvPolynomialInProof_1042 I) ∈
      LinearMap.range ((Ideal.Quotient.mkₐ R 𝔞).toLinearMap ∘ₗ
        (homogeneousSubmodule ι R (m + 1 * N)).subtype) :=
    fun I _ => ⟨⟨mvPolynomialInProof_1042 I, by rw [one_mul, mem_homogeneousSubmodule]; exact hIsHomogeneousIdentity_10 I⟩, rfl⟩
  let y : ι → Module.End R (MvPolynomial ι R ⧸ 𝔞) :=
    fun c => LinearMap.mulLeft R (Ideal.Quotient.mk 𝔞 (X c))
  let mvPolynomialInProof_1041 : Finset ι → MvPolynomial ι R := fun J =>
    ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (X j ^ N * mvPolynomialInProof_1042 (J.erase j))
  have hPowMulLeft (J : Finset ι) :
      UniformCechExactness.filterCard y N (fun I => Ideal.Quotient.mk 𝔞 (mvPolynomialInProof_1042 I)) J =
        Ideal.Quotient.mk 𝔞 (mvPolynomialInProof_1041 J) := by
    simp [y, mvPolynomialInProof_1041, UniformCechExactness.filterCard, LinearMap.pow_mulLeft, map_sum]
  have pairInProof_27 (a b : ι) (hab : a < b) : aeval (fun a => (x a : K)) (mvPolynomialInProof_1041 {a, b}) = 0 := by
    simp [mvPolynomialInProof_1041, mvPolynomialInProof_1042, Finset.sum_pair hab.ne, hEvalNeZero, Finset.filter_insert,
      Finset.filter_singleton, hab, hab.not_gt, hab.ne, hab.ne']
    ring
  have hIdealIdentity_4 (J : Finset ι) (hJImpl : J.card = 1 + 1) : ∃ N', (UniformCechExactness.endInProof_7 y J ^ N')
      (UniformCechExactness.filterCard y N (fun I => Ideal.Quotient.mk 𝔞 (mvPolynomialInProof_1042 I)) J) = 0 := by
    have hF : (mvPolynomialInProof_1041 J).IsHomogeneous (N + (m + N)) := IsHomogeneous.sum _ _ _ fun j _ =>
      (mem_homogeneousSubmodule _ _).1 (zsmul_mem ((mem_homogeneousSubmodule _ _).2
        ((isHomogeneous_X_pow j N).mul (hIsHomogeneousIdentity_10 _))) _)
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hJImpl
    have hF0 : aeval (fun a => (x a : K)) (mvPolynomialInProof_1041 {a, b}) = 0 := by
      rcases hab.lt_or_gt with h | h
      · exact pairInProof_27 a b h
      · rw [Finset.pair_comm]
        exact pairInProof_27 b a h
    obtain ⟨k, hk⟩ := hx.castRingHomMemIdeal _ _ hF hF0 a
    refine ⟨k, ?_⟩
    obtain ⟨u, hu⟩ := List.dvd_prod (List.mem_map_of_mem (f := fun c => Ideal.Quotient.mk 𝔞 (X c))
      ((Finset.mem_sort (r := (· ≤ ·))).2 (Finset.mem_insert_self a {b})))
    rw [hPowMulLeft, linearMapIdentity_20, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, hu, mul_pow,
      mul_right_comm, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem.2 hk, zero_mul]
  obtain ⟨N', b, hb, hIdealQuotient⟩ := hV N (fun I => Ideal.Quotient.mk 𝔞 (mvPolynomialInProof_1042 I)) hmem hIdealIdentity_4
  obtain ⟨⟨G₀, hG₀⟩, e₀⟩ := hb ∅ (by simp)
  have e : Ideal.Quotient.mk 𝔞 G₀ = b ∅ := e₀
  obtain ⟨a⟩ := ‹Nonempty ι›
  have key : (x a : K) ^ N' * ((x a : K) ^ N * z) =
      (x a : K) ^ (N + N') * aeval (fun a => (x a : K)) G₀ := by
    simpa [linearMapIdentity_20, UniformCechExactness.filterCard, LinearMap.pow_mulLeft, ← e, subringInProof_273, mvPolynomialInProof_1042, hEvalNeZero,
      Finset.filter_singleton] using congrArg ev (hIdealQuotient {a} (Finset.card_singleton a))
  refine ⟨G₀, by simpa [mem_homogeneousSubmodule] using hG₀, ?_⟩
  exact ((x a).isUnit.pow (N + N')).mul_left_cancel (by rw [← key]; ring)

end Arithmetic.AbelianHeights.PDerivationLifts
