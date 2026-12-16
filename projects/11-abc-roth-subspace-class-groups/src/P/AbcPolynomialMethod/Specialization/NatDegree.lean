import P.AbcPolynomialMethod.WittRootLifting.IsAlgClosedSubfieldCondition

noncomputable section

namespace ExplicitBounds.elimIdentity_128

open ArithmeticProofFramework Polynomial

section Algebra

variable {S : Type} [CommRing S]

private theorem mulIdentity_1099 {d w b t β b' : S} {K : ℕ}
    (hD : IsUnit (d * w ^ K * b * t)) (h : d * w ^ K * b * t * β = w ^ K * b * t * b') :
    d * β = b' :=
  hD.mul_left_cancel (by linear_combination d * h)

private theorem mulEqPow_48 {d w b t u Z c P : S} {K j : ℕ} (hJLeK : j ≤ K)
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = w ^ (K - j) * b * t * c * P) : d * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w hJLeK
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination d * h - (d * b * t * c * P * w ^ (K - j)) * hq +
      (d * b * t * c * P * u ^ j) * hK)

private theorem mulEqPow_86 {d w b' b t u Z c P : S} {K j : ℕ} (hJLeK : j ≤ K)
    (hD : IsUnit (d * w ^ K * (b' * b) * t)) (hu : u * w = 1)
    (h : d * w ^ K * (b' * b) * t * Z = d * w ^ (K - j) * b' * t * c * P) :
    b * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w hJLeK
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination b * h - (d * b' * b * t * c * P * w ^ (K - j)) * hq +
      (d * b' * b * t * c * P * u ^ j) * hK)

private theorem zEqPow_3 {d w b t u Z g : S} {K e : ℕ} (hELeK : e ≤ K)
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ (K - e) * b * t * g) : Z = g * u ^ e := by
  have hK : w ^ (K - e) * w ^ e = w ^ K := pow_sub_mul_pow w hELeK
  have hq : (u * w) ^ e = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination h - (d * b * t * g * w ^ (K - e)) * hq + (d * b * t * g * u ^ e) * hK)

private theorem powEqOne_74 {d w b t u Z : S} {K N m : ℕ}
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ K * b * (w ^ N) ^ m) : t * (u ^ N) ^ m * Z = 1 := by
  have hq : ((u * w) ^ N) ^ m = 1 := by rw [hu, one_pow, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination (t * (u ^ N) ^ m) * h + (d * w ^ K * b * t) * hq)

private theorem powIdentity_456 {a c u : S} {e : ℕ} (he : 0 < e) :
    a * c ^ (e - 1) * u ^ e = a * (c * u) ^ (e - 1) * u := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

private theorem powIdentity_540 {g w u : S} {e j N : ℕ} (hu : u * w = 1)
    (hN : e + j = N) : g * u ^ e = g * w ^ j * u ^ N := by
  subst hN
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  linear_combination (-(g * u ^ e)) * hq

private theorem rangeIdentity_287 (a : ℕ → S) (w s : S) (m : ℕ) (hs : s * w = 1) :
    (∑ k ∈ Finset.range (m + 1), a k * w ^ (m - k)) * s ^ m =
      ∑ k ∈ Finset.range (m + 1), a k * s ^ k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 : s ^ (m - k) * s ^ k = s ^ m := pow_sub_mul_pow s (Finset.mem_range_succ_iff.mp hk)
  have h2 : (s * w) ^ (m - k) = 1 := by rw [hs, one_pow]
  linear_combination (-(a k * w ^ (m - k))) * h1 + (a k * s ^ k) * h2

end Algebra

variable {γ σ ν : Type}

def mvPolynomialInProof_634 (γ σ ν : Type) :
    MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ →+* MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (MvPolynomial.rename (Sum.map id (Sum.map id some))).toRingHom

def mvPolynomialInProof_466 (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  a.eval₂ (mvPolynomialInProof_634 γ σ ν) (MvPolynomial.X (.inr (.inr none)))

private theorem mvPolynomialIdentity_563 {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) :
    (mvPolynomialInProof_13 c x).comp (mvPolynomialInProof_634 γ σ ν) = mvPolynomialInProof_13 c (x ∘ Sum.map id some) :=
  MvPolynomial.ringHom_ext (fun r => by simp [mvPolynomialInProof_13, mvPolynomialInProof_634])
    (fun i => by rcases i with g | l <;> simp [mvPolynomialInProof_13, mvPolynomialInProof_634])

private theorem mvPolynomialIdentity_675 {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    mvPolynomialInProof_13 c x (mvPolynomialInProof_466 a) =
      (a.map (mvPolynomialInProof_13 c (x ∘ Sum.map id some))).eval (x (.inr none)) := by
  rw [mvPolynomialInProof_466, hom_eval₂, mvPolynomialIdentity_563, eval_map]
  simp [mvPolynomialInProof_13]

private theorem mvPolynomialIdentity_604 {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) (q : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ) :
    mvPolynomialInProof_13 c x (mvPolynomialInProof_634 γ σ ν q) = mvPolynomialInProof_13 c (x ∘ Sum.map id some) q :=
  RingHom.congr_fun (mvPolynomialIdentity_563 c x) q

variable {ζ φ : Type} (𝒜 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ φ) (M : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

def mvPolynomialInProof_566 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := mvPolynomialInProof_466 (derivative 𝒜.W)

def natDegreeInProof_18 : ℕ := 𝒜.W.natDegree + M + 1

def mvPolynomialInProof_551 (j : Fin 𝒜.W.natDegree) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (-1) ^ (𝒜.W.natDegree - j) * mvPolynomialInProof_466 (hasseDeriv (𝒜.W.natDegree - j) 𝒜.W) *
    mvPolynomialInProof_466 𝒜.W ^ (𝒜.W.natDegree - j - 1)

def mvPolynomialInProof_453 : (MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ)[X] :=
  MvPolynomial.aeval (fun j => C (mvPolynomialInProof_551 𝒜 j * mvPolynomialInProof_566 𝒜 ^ (j : ℕ)) * X) τ

def mvPolynomialInProof_494 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  ∑ k ∈ Finset.range ((mvPolynomialInProof_453 𝒜 τ).natDegree + 1),
    (mvPolynomialInProof_453 𝒜 τ).coeff k *
      (mvPolynomialInProof_566 𝒜 ^ 𝒜.W.natDegree) ^ ((mvPolynomialInProof_453 𝒜 τ).natDegree - k)

private theorem mvPolynomialIdentity_662 {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) {u : S} (hu : u * mvPolynomialInProof_13 c x (mvPolynomialInProof_566 𝒜) = 1) :
    mvPolynomialInProof_13 c x (mvPolynomialInProof_494 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (mvPolynomialInProof_453 𝒜 τ).natDegree =
      MvPolynomial.aeval
          (fun j => mvPolynomialInProof_13 c x (mvPolynomialInProof_551 𝒜 j * mvPolynomialInProof_566 𝒜 ^ (j : ℕ)) *
        u ^ 𝒜.W.natDegree) τ := by
  have hs : u ^ 𝒜.W.natDegree * mvPolynomialInProof_13 c x (mvPolynomialInProof_566 𝒜) ^ 𝒜.W.natDegree = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [mvPolynomialInProof_494, map_sum, Finset.sum_mul]
  simp only [map_mul, map_pow]
  rw [← Finset.sum_mul, rangeIdentity_287 _ _ _ _ hs, ← eval₂_eq_sum_range,
    mvPolynomialInProof_453, ← coe_eval₂RingHom, MvPolynomial.map_aeval]
  congr 1
  ext <;> simp [eval₂_pow]

variable [Fintype φ] [DecidableEq φ]

def mvPolynomialInProof_557 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := ∏ f, mvPolynomialInProof_466 (𝒜.β f)

def mvPolynomialInProof_128 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  mvPolynomialInProof_634 γ σ ν 𝒜.D * mvPolynomialInProof_566 𝒜 ^ natDegreeInProof_18 𝒜 M * mvPolynomialInProof_557 𝒜 * mvPolynomialInProof_494 𝒜 τ

def natDegreeMvPolynomial_2 (f : φ) :
    arithmeticAbelianHeights_4 𝒜.W.natDegree M ζ → MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ
  | .inl j => mvPolynomialInProof_634 γ σ ν 𝒜.D * mvPolynomialInProof_566 𝒜 ^ (natDegreeInProof_18 𝒜 M - (𝒜.W.natDegree - j)) *
      mvPolynomialInProof_557 𝒜 * mvPolynomialInProof_494 𝒜 τ * mvPolynomialInProof_551 𝒜 j
  | .inr (.inl (some i, j)) => mvPolynomialInProof_566 𝒜 ^ (natDegreeInProof_18 𝒜 M - j) * mvPolynomialInProof_557 𝒜 *
      mvPolynomialInProof_494 𝒜 τ * mvPolynomialInProof_466 (hasseDeriv j (𝒜.z f i)) * (-mvPolynomialInProof_466 𝒜.W) ^ (j : ℕ)
  | .inr (.inl (none, j)) => mvPolynomialInProof_634 γ σ ν 𝒜.D * mvPolynomialInProof_566 𝒜 ^ (natDegreeInProof_18 𝒜 M - j) *
      (∏ g ∈ Finset.univ.erase f, mvPolynomialInProof_466 (𝒜.β g)) * mvPolynomialInProof_494 𝒜 τ *
      mvPolynomialInProof_466 (hasseDeriv j (𝒜.β f)) * (-mvPolynomialInProof_466 𝒜.W) ^ (j : ℕ)
  | .inr (.inr ()) => mvPolynomialInProof_634 γ σ ν 𝒜.D * mvPolynomialInProof_566 𝒜 ^ natDegreeInProof_18 𝒜 M *
      mvPolynomialInProof_557 𝒜 * (mvPolynomialInProof_566 𝒜 ^ 𝒜.W.natDegree) ^ (mvPolynomialInProof_453 𝒜 τ).natDegree

def natDegreeInProof_11 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ Option ν) (arithmeticAbelianHeights_4 𝒜.W.natDegree M ζ) φ where
  D := mvPolynomialInProof_128 𝒜 M τ
  W := X
  z f w := C (natDegreeMvPolynomial_2 𝒜 M τ f w)
  β f := C (mvPolynomialInProof_566 𝒜 ^ natDegreeInProof_18 𝒜 M * mvPolynomialInProof_557 𝒜 * mvPolynomialInProof_494 𝒜 τ *
    mvPolynomialInProof_466 (𝒜.β f))
  monic := monic_X

theorem natDegreeInProof_8 : MvPolynomialNatDegreeValuesWittData 𝒜 M τ (natDegreeInProof_11 𝒜 M τ) where
  trivial := rfl
  values := by
    intro S _ c x hD
    dsimp only
    have hD' : IsUnit (mvPolynomialInProof_13 c x (mvPolynomialInProof_128 𝒜 M τ)) := hD
    simp only [mvPolynomialInProof_128, map_mul, map_pow] at hD'
    have hIsUnitOfMulIsUnitLeftIdentity := isUnit_of_mul_isUnit_left hD'
    have hDistBound_9 := isUnit_of_mul_isUnit_left hIsUnitOfMulIsUnitLeftIdentity
    have hb := isUnit_of_mul_isUnit_right hIsUnitOfMulIsUnitLeftIdentity
    have hw := (isUnit_pow_iff (by unfold natDegreeInProof_18; omega : natDegreeInProof_18 𝒜 M ≠ 0)).mp
      (isUnit_of_mul_isUnit_right hDistBound_9)
    obtain ⟨u, hu⟩ := hw.exists_left_inv
    have logHeightLeFinrank (a) : (a.map (mvPolynomialInProof_13 c (x ∘ Sum.map id some))).eval (x (.inr none)) =
        mvPolynomialInProof_13 c x (mvPolynomialInProof_466 a) := (mvPolynomialIdentity_675 c x a).symm
    have hχ (q) :
        mvPolynomialInProof_13 c (x ∘ Sum.map id some) q = mvPolynomialInProof_13 c x (mvPolynomialInProof_634 γ σ ν q) :=
      (mvPolynomialIdentity_604 c x q).symm
    refine ⟨u, by rw [derivative_map, logHeightLeFinrank]; exact hu, by
      rw [hχ]; exact isUnit_of_mul_isUnit_left hDistBound_9, fun f => ?_⟩
    have hsplit : mvPolynomialInProof_13 c x (mvPolynomialInProof_557 𝒜) =
        mvPolynomialInProof_13 c x (∏ g ∈ Finset.univ.erase f, mvPolynomialInProof_466 (𝒜.β g)) *
          mvPolynomialInProof_13 c x (mvPolynomialInProof_466 (𝒜.β f)) := by
      rw [mvPolynomialInProof_557, ← Finset.prod_erase_mul _ _ (Finset.mem_univ f), map_mul]
    have hbf : IsUnit (mvPolynomialInProof_13 c x (mvPolynomialInProof_466 (𝒜.β f))) :=
      isUnit_of_mul_isUnit_right (hsplit ▸ hb)
    refine ⟨by rw [logHeightLeFinrank]; exact hbf, fun β hβ => ?_, fun Z hZImpl => ?_⟩
    · have h : mvPolynomialInProof_13 c x (mvPolynomialInProof_128 𝒜 M τ) * β = mvPolynomialInProof_13 c x
          (mvPolynomialInProof_566 𝒜 ^ natDegreeInProof_18 𝒜 M * mvPolynomialInProof_557 𝒜 * mvPolynomialInProof_494 𝒜 τ *
            mvPolynomialInProof_466 (𝒜.β f)) := hβ.trans (eval₂_C _ _)
      simp only [mvPolynomialInProof_128, map_mul, map_pow] at h
      rw [hχ, logHeightLeFinrank]
      exact mulIdentity_1099 hD' h
    have h (w) : mvPolynomialInProof_13 c x (mvPolynomialInProof_128 𝒜 M τ) * Z w =
        mvPolynomialInProof_13 c x (natDegreeMvPolynomial_2 𝒜 M τ f w) := (hZImpl w).trans (eval₂_C _ _)
    have hY (j : Fin 𝒜.W.natDegree) :
        Z (.inl j) = mvPolynomialInProof_13 c x (mvPolynomialInProof_551 𝒜 j) * u ^ (𝒜.W.natDegree - j) := by
      have hj := h (.inl j)
      simp only [natDegreeMvPolynomial_2, mvPolynomialInProof_128, map_mul, map_pow] at hj
      exact zEqPow_3 (by unfold natDegreeInProof_18; omega) hD' hu hj
    refine ⟨fun j => ?_, fun i j => ?_, fun j => ?_, ?_⟩
    · rw [hY j]
      simp only [hasseDeriv_map, logHeightLeFinrank, mvPolynomialInProof_551, map_mul, map_pow, map_neg, map_one]
      exact powIdentity_456 (by omega)
    · have hj := h (.inr (.inl (some i, j)))
      simp only [natDegreeMvPolynomial_2, mvPolynomialInProof_128, map_mul, map_pow, map_neg] at hj
      simp only [hasseDeriv_map, logHeightLeFinrank, hχ]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact mulEqPow_48 (by unfold natDegreeInProof_18; omega) hD' hu hj
    · have hj := h (.inr (.inl (none, j)))
      simp only [natDegreeMvPolynomial_2, mvPolynomialInProof_128, map_mul, map_pow, map_neg] at hj
      rw [hsplit] at hj hD'
      simp only [hasseDeriv_map, logHeightLeFinrank]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact mulEqPow_86 (by unfold natDegreeInProof_18; omega) hD' hu hj
    · have hj := h (.inr (.inr ()))
      simp only [natDegreeMvPolynomial_2, mvPolynomialInProof_128, map_mul, map_pow] at hj
      have hτ : MvPolynomial.aeval (fun j => Z (.inl j)) τ =
          mvPolynomialInProof_13 c x (mvPolynomialInProof_494 𝒜 τ) *
            (u ^ 𝒜.W.natDegree) ^ (mvPolynomialInProof_453 𝒜 τ).natDegree := by
        rw [mvPolynomialIdentity_662 𝒜 τ c x hu]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        rw [hY j, map_mul, map_pow]
        exact powIdentity_540 hu (by omega)
      rw [hτ]
      exact powEqOne_74 hD' hu hj
  ne_zero := by
    intro F _ c x
    dsimp only
    intro hD0 hW hW' hβ hτ
    change mvPolynomialInProof_13 c x (mvPolynomialInProof_128 𝒜 M τ) ≠ 0
    have hw : mvPolynomialInProof_13 c x (mvPolynomialInProof_566 𝒜) ≠ 0 := by
      rwa [mvPolynomialInProof_566, mvPolynomialIdentity_675, ← derivative_map]
    have hAlgebraMapCoeff : mvPolynomialInProof_13 c x (mvPolynomialInProof_466 𝒜.W) = 0 := by rwa [mvPolynomialIdentity_675]
    set u := (mvPolynomialInProof_13 c x (mvPolynomialInProof_566 𝒜))⁻¹
    have hu : u * mvPolynomialInProof_13 c x (mvPolynomialInProof_566 𝒜) = 1 := inv_mul_cancel₀ hw
    have hY (j : Fin 𝒜.W.natDegree) :
        mvPolynomialInProof_13 c x (mvPolynomialInProof_551 𝒜 j * mvPolynomialInProof_566 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree =
          if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      have hAddLeN := j.isLt
      split_ifs with hj
      · have h1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have hp : u ^ 𝒜.W.natDegree = u ^ (j : ℕ) * u := by rw [← pow_succ, hj]
        have hq : (u * mvPolynomialInProof_13 c x (mvPolynomialInProof_566          𝒜)) ^ ((j : ℕ) + 1) = 1 := by
          rw [hu, one_pow]
        have hd : mvPolynomialInProof_466 (derivative 𝒜.W) = mvPolynomialInProof_566 𝒜 := rfl
        simp only [mvPolynomialInProof_551, h1, Nat.sub_self,        pow_zero, pow_one, hasseDeriv_one, hd, map_mul,
          map_pow, map_neg, map_one, mul_one]
        linear_combination
          (-(mvPolynomialInProof_13 c x (mvPolynomialInProof_566 𝒜) * mvPolynomialInProof_13       c x (mvPolynomialInProof_566 𝒜) ^ (j : ℕ))) *
              hp - hq
      · have h1 : 𝒜.W.natDegree - (j : ℕ) - 1 ≠ 0 := by omega
        simp only [mvPolynomialInProof_551, map_mul, map_pow, hAlgebraMapCoeff,   zero_pow h1, mul_zero, zero_mul]
    have ht : mvPolynomialInProof_13 c x (mvPolynomialInProof_494 𝒜 τ) ≠ 0 := by
      intro h0
      have h2 := mvPolynomialIdentity_662 𝒜 τ c x hu
      simp only [h0, zero_mul, hY] at h2
      exact hτ h2.symm
    have hb : mvPolynomialInProof_13 c x (mvPolynomialInProof_557 𝒜) ≠ 0 := by
      rw [mvPolynomialInProof_557, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun f _ => by rw [mvPolynomialIdentity_675]; exact hβ f
    have hd : mvPolynomialInProof_13 c x (mvPolynomialInProof_634 γ σ ν 𝒜.D) ≠ 0 := by
      rwa [mvPolynomialIdentity_604]
    simp only [mvPolynomialInProof_128, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hw)) hb) ht

theorem existsOfFiniteNatDegree {γ σ ν ζ φ : Type} [Finite φ] (𝒜 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ) : ∃ ℬ, MvPolynomialNatDegreeValuesWittData 𝒜 M τ ℬ := by
  classical
  have := Fintype.ofFinite φ
  exact ⟨natDegreeInProof_11 𝒜 M τ, natDegreeInProof_8 𝒜 M τ⟩

end ExplicitBounds.elimIdentity_128
