module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.EtaleCoordinates

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra

section ClsPrimesCondition_2
variable {τ L : Type} [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L]
  (O : Subalgebra (MvPolynomial τ ℚ) L) (D : MvPolynomial τ ℚ)

abbrev idealInProof_49 : Ideal O := (Ideal.span {algebraMap (MvPolynomial τ ℚ) O D}).radical

omit [Fintype τ] in
theorem existsIdealMemSpanSingleton {y : O} (hy : y ∈ Ideal.span {algebraMap (MvPolynomial τ ℚ) O D}) :
    ∃ c ∈ O, (y : L) = D • c := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hy
  refine ⟨c, c.2, ?_⟩
  rw [← hc, Algebra.smul_def, mul_comm]
  rfl

omit [Fintype τ] in
theorem idealIff_16 {x : L} :
    x ∈ arithmeticInProof_64 O D ↔ ∃ h : x ∈ O, (⟨x, h⟩ : O) ∈ idealInProof_49 O D := by
  constructor
  · rintro ⟨hx, n, y, hy, h⟩
    refine ⟨hx, n, Ideal.mem_span_singleton'.2 ⟨⟨y, hy⟩, Subtype.ext ?_⟩⟩
    change y * algebraMap (MvPolynomial τ ℚ) L D = x ^ n
    rw [h, Algebra.smul_def, mul_comm]
  · rintro ⟨hx, n, hn⟩
    obtain ⟨c, hc, h⟩ := existsIdealMemSpanSingleton O D hn
    exact ⟨hx, n, c, hc, h⟩

omit [Fintype τ] in
theorem mulMembership_75 {x y : L} (hy : y ∈ O) (hx : x ∈ arithmeticInProof_64 O D) : y * x ∈ arithmeticInProof_64 O D := by
  obtain ⟨hx, hI⟩ := (idealIff_16 O D).1 hx
  exact (idealIff_16 O D).2 ⟨O.mul_mem hy hx, Ideal.mul_mem_left _ (⟨y, hy⟩ : O) hI⟩

omit [Fintype τ] in
theorem addMembership_58 {x y : L} (hx : x ∈ arithmeticInProof_64 O D) (hy : y ∈ arithmeticInProof_64 O D) :
    x + y ∈ arithmeticInProof_64 O D := by
  obtain ⟨hx, hxI⟩ := (idealIff_16 O D).1 hx
  obtain ⟨hy, hyI⟩ := (idealIff_16 O D).1 hy
  exact (idealIff_16 O D).2 ⟨O.add_mem hx hy, Ideal.add_mem _ hxI hyI⟩

omit [Fintype τ] in
theorem algebraMapMembership_48 : algebraMap (MvPolynomial τ ℚ) L D ∈ arithmeticInProof_64 O D :=
  ⟨O.algebraMap_mem D, 1, 1, O.one_mem, by rw [pow_one, Algebra.smul_def, mul_one]⟩

def subalgebraMvPolynomial_8 : Subalgebra (MvPolynomial τ ℚ) L where
  carrier := multipliersInProof (arithmeticInProof_64 O D)
  mul_mem' {a b} ha hb x hx := by
    rw [mul_assoc]
    exact ha _ (hb x hx)
  one_mem' x hx := by rwa [one_mul]
  add_mem' {a b} ha hb x hx := by
    rw [add_mul]
    exact addMembership_58 O D (ha x hx) (hb x hx)
  zero_mem' x hx := by
    rw [zero_mul]
    simpa using mulMembership_75 O D O.zero_mem hx
  algebraMap_mem' a x hx := mulMembership_75 O D (O.algebraMap_mem a) hx

omit [Fintype τ] in
theorem multipliersIdentity_2 : (subalgebraMvPolynomial_8 O D : Set L) = multipliersInProof (arithmeticInProof_64 O D) := rfl

omit [Fintype τ] in
theorem oBound_3 : O ≤ subalgebraMvPolynomial_8 O D := fun _ hy _ hx => mulMembership_75 O D hy hx

theorem toSubmoduleInProof_10 (hfg : O.toSubmodule.FG) (hD : algebraMap (MvPolynomial τ ℚ) L D ≠ 0) :
    (subalgebraMvPolynomial_8 O D).toSubmodule.FG := by
  refine (hfg.map (LinearMap.mulLeft (MvPolynomial τ ℚ) (algebraMap (MvPolynomial τ ℚ) L D)⁻¹)).of_le ?_
  intro y hy
  refine Submodule.mem_map.2 ⟨y * algebraMap (MvPolynomial τ ℚ) L D, (hy _ (algebraMapMembership_48 O D)).1, ?_⟩
  rw [LinearMap.mulLeft_apply, mul_comm y, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]

theorem modularFormLeZMod (hfg : O.toSubmodule.FG) : ∃ N : ℕ,
    idealInProof_49 O D ^ N ≤ Ideal.span {algebraMap (MvPolynomial τ ℚ) O D} := by
  have : Module.Finite (MvPolynomial τ ℚ) O := .of_fg hfg
  have : IsNoetherianRing O := IsNoetherianRing.of_finite (MvPolynomial τ ℚ) O
  exact Ideal.exists_pow_le_of_le_radical_of_fg le_rfl (IsNoetherian.noetherian _)

theorem toSubmoduleInProof_8 (hfg : O.toSubmodule.FG) (hD : algebraMap (MvPolynomial τ ℚ) L D ≠ 0)
    (hO : MvPolynomialPrimeCondition O.toSubmodule) : MvPolynomialPrimeCondition (subalgebraMvPolynomial_8 O D).toSubmodule := by
  obtain ⟨N, hN⟩ := modularFormLeZMod O D hfg
  have hpowImpl : ∀ x ∈ arithmeticInProof_64 O D, ∃ c ∈ O, x ^ N = D • c := fun x hx => by
    obtain ⟨h, hI⟩ := (idealIff_16 O D).1 hx
    exact existsIdealMemSpanSingleton O D (hN (Ideal.pow_mem_pow hI N))
  intro x hx j hj
  have hzO : x * j ∈ O := hO _ fun π hπ => by
    obtain ⟨a, ha, hax⟩ := hx π hπ
    exact ⟨a, ha, by rw [← smul_mul_assoc]; exact (hax j hj).1⟩
  have hw : (algebraMap (MvPolynomial τ ℚ) L D)⁻¹ * (x * j) ^ N ∈ O := hO _ fun π hπ => by
    obtain ⟨a, ha, hax⟩ := hx π hπ
    obtain ⟨c, hc, cardInProof_126⟩ := hpowImpl _ (hax j hj)
    refine ⟨a ^ N, fun h => ha (hπ.dvd_of_dvd_pow h), ?_⟩
    rw [smul_mul_assoc, smul_pow, Algebra.smul_def, Algebra.smul_def] at cardInProof_126
    rw [Algebra.smul_def, mul_left_comm, cardInProof_126, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]
    exact hc
  exact ⟨hzO, N, _, hw, by rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hD, one_mul]⟩

theorem rMemO_2 (hfg : O.toSubmodule.FG)
    (hint : ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → D • x ∈ O) (hle : subalgebraMvPolynomial_8 O D ≤ O)
    (r : L) (hr : IsIntegral (MvPolynomial τ ℚ) r) : r ∈ O := by
  obtain ⟨N, hN⟩ := modularFormLeZMod O D hfg
  have hIsIntegralIdentity_13 : ∀ x ∈ O, IsIntegral (MvPolynomial τ ℚ) x := IsIntegral.of_mem_of_fg O hfg
  have step : ∀ k, (∀ x ∈ idealInProof_49 O D ^ (k + 1), r * (x : L) ∈ O) →
      ∀ x ∈ idealInProof_49 O D ^ k, r * (x : L) ∈ O := by
    intro k hk x hx
    apply hle
    intro j hj
    obtain ⟨hFormallyUnramified, hCardLeCardIdentity⟩ := (idealIff_16 O D).1 hj
    have hyjImpl : r * x * j ∈ O := by
      rw [mul_assoc]
      exact hk (x * ⟨j, hFormallyUnramified⟩) (by rw [pow_succ]; exact Ideal.mul_mem_mul hx hCardLeCardIdentity)
    obtain ⟨_, n, c, hc, hjn⟩ := hj
    refine ⟨hyjImpl, 2 * n, D • ((r * x) ^ (2 * n) * c ^ 2),
      hint _ (((hr.mul (hIsIntegralIdentity_13 _ x.2)).pow _).mul ((hIsIntegralIdentity_13 c hc).pow 2)), ?_⟩
    rw [mul_pow, pow_mul' j 2 n, hjn]
    simp only [Algebra.smul_def]
    ring
  have base : ∀ x ∈ idealInProof_49 O D ^ N, r * (x : L) ∈ O := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := existsIdealMemSpanSingleton O D (hN hx)
    rw [hxc, mul_smul_comm]
    exact hint _ (hr.mul (hIsIntegralIdentity_13 c hc))
  have down : ∀ i k, k + i = N → ∀ x ∈ idealInProof_49 O D ^ k, r * (x : L) ∈ O := by
    intro i
    induction i with
    | zero => intro k hk; rw [add_zero] at hk; subst hk; exact base
    | succ i ih => intro k hk; exact step k (ih (k + 1) (by omega))
  simpa using down N 0 (zero_add N) 1 (by simp)

end ClsPrimesCondition_2

theorem hDAlgebraMap : SubalgebraMvPolynomialCondition_2 := by
  intro τ L _ _ _ _ _ _ O D hfg hD hint
  have hD' : algebraMap (MvPolynomial τ ℚ) L D ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)) L]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hD)
  exact ⟨subalgebraMvPolynomial_8 O D, multipliersIdentity_2 O D, oBound_3 O D, toSubmoduleInProof_10 O D hfg hD',
    toSubmoduleInProof_8 O D hfg hD', fun hle => rMemO_2 O D hfg hint hle⟩

end Arithmetic.EffectiveAlgebra
