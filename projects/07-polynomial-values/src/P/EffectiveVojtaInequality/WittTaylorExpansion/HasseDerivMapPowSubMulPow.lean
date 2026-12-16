module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.HasseDerivWittVector

@[expose] public section

noncomputable section
namespace Arithmetic.V.UniformlyEncardCondition
open ArithmeticProofFramework Arithmetic.V Polynomial

namespace HasseDerivOneHasseDerivMapTheory

section Algebra
variable {S : Type} [CommRing S]

theorem mulIdentity_623 {d w b t β coeffEqSign : S} {K : ℕ} (hD : IsUnit (d * w ^ K * b * t))
    (h : d * w ^ K * b * t * β = w ^ K * b * t * coeffEqSign) : d * β = coeffEqSign :=
  hD.mul_left_cancel (by linear_combination d * h)

theorem mulEqPow_37 {d w b t u Z c P : S} {K j : ℕ} (hJLeK : j ≤ K) (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = w ^ (K - j) * b * t * c * P) : d * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w hJLeK
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination d * h - (d * b * t * c * P * w ^ (K - j)) * hq + (d * b * t * c * P * u ^ j) * hK)

theorem mulEqPow_39 {d w b' coeffEqSign t u Z c P : S} {K j : ℕ} (hJLeK : j ≤ K)
    (hD : IsUnit (d * w ^ K * (b' * coeffEqSign) * t)) (hu : u * w = 1)
    (h : d * w ^ K * (b' * coeffEqSign) * t * Z = d * w ^ (K - j) * b' * t * c * P) : coeffEqSign * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w hJLeK
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination coeffEqSign * h - (d * b' * coeffEqSign * t * c * P * w ^ (K - j)) * hq + (d * b' * coeffEqSign * t * c * P * u ^ j) * hK)

theorem zEqPow_2 {d w b t u Z g : S} {K e : ℕ} (hELeK : e ≤ K) (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = d * w ^ (K - e) * b * t * g) : Z = g * u ^ e := by
  have hK : w ^ (K - e) * w ^ e = w ^ K := pow_sub_mul_pow w hELeK
  have hq : (u * w) ^ e = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination h - (d * b * t * g * w ^ (K - e)) * hq + (d * b * t * g * u ^ e) * hK)

theorem powEqOne_20 {d w b t u Z : S} {K N m : ℕ} (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ K * b * (w ^ N) ^ m) : t * (u ^ N) ^ m * Z = 1 := by
  have hq : ((u * w) ^ N) ^ m = 1 := by rw [hu, one_pow, one_pow]
  exact hD.mul_left_cancel (by linear_combination (t * (u ^ N) ^ m) * h + (d * w ^ K * b * t) * hq)

theorem powIdentity_338 {a c u : S} {e : ℕ} (he : 0 < e) :
    a * c ^ (e - 1) * u ^ e = a * (c * u) ^ (e - 1) * u := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

theorem powIdentity_318 {g w u : S} {e j N : ℕ} (hu : u * w = 1) (hN : e + j = N) :
    g * u ^ e = g * w ^ j * u ^ N := by
  subst hN
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  linear_combination (-(g * u ^ e)) * hq

theorem rangeIdentity_92 (a : ℕ → S) (w s : S) (m : ℕ) (hs : s * w = 1) :
    (∑ k ∈ Finset.range (m + 1), a k * w ^ (m - k)) * s ^ m = ∑ k ∈ Finset.range (m + 1), a k * s ^ k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : s ^ (m - k) * s ^ k = s ^ m := pow_sub_mul_pow s hk'
  have h2 : (s * w) ^ (m - k) = 1 := by rw [hs, one_pow]
  linear_combination (-(a k * w ^ (m - k))) * h1 + (a k * s ^ k) * h2

theorem mvPolynomialIdentity_7 {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B)
    (g : ι → A) (τ : MvPolynomial ι ℤ) : φ (MvPolynomial.aeval g τ) = MvPolynomial.aeval (φ ∘ g) τ := by
  have : φ.comp (MvPolynomial.aeval g).toRingHom = (MvPolynomial.aeval (φ ∘ g)).toRingHom :=
    MvPolynomial.ringHom_ext (fun r : ℤ => by simp) (fun i => by simp)
  exact RingHom.congr_fun this τ

end Algebra

def mvPolynomialIdentity_12 (γ σ ν : Type) : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ →+* MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (MvPolynomial.rename (Sum.map id (Sum.map id some))).toRingHom

variable {γ σ ν : Type}

def mvPolynomialInProof_212 (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  a.eval₂ (mvPolynomialIdentity_12 γ σ ν) (MvPolynomial.X (.inr (.inr none)))

theorem derivationIdentity_64 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) :
    (derivationInProof_2 c x).comp (mvPolynomialIdentity_12 γ σ ν) = derivationInProof_2 c (x ∘ Sum.map id some) :=
  MvPolynomial.ringHom_ext (fun r => by simp [derivationInProof_2, mvPolynomialIdentity_12])
    (fun i => by rcases i with g | l <;> simp [derivationInProof_2, mvPolynomialIdentity_12])

theorem derivationIdentity_65 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S)
    (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    derivationInProof_2 c x (mvPolynomialInProof_212 a) = (a.map (derivationInProof_2 c (x ∘ Sum.map id some))).eval (x (.inr none)) := by
  rw [mvPolynomialInProof_212, hom_eval₂, derivationIdentity_64, eval_map]
  congr 1
  simp [derivationInProof_2]

theorem evalDerivationEqDerivation_2 {ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : MvPolynomial (γ ⊕ ι) ℤ) :
    evalDerivation c x 0 (C a) = derivationInProof_2 c x a :=
  eval₂_C _ _

variable {ζ φ : Type} (𝒜 : UniformlyEncardCondition γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

def mvPolynomialInProof_106 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := mvPolynomialInProof_212 (derivative 𝒜.W)

def eeInProof : ℕ := 𝒜.W.natDegree + M + 1

def mvPolynomialInProof_218 (j : Fin 𝒜.W.natDegree) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (-1) ^ (𝒜.W.natDegree - j) * mvPolynomialInProof_212 (hasseDeriv (𝒜.W.natDegree - j) 𝒜.W) *
    mvPolynomialInProof_212 𝒜.W ^ (𝒜.W.natDegree - j - 1)

def mvPolynomialInProof_226 : (MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ)[X] :=
  MvPolynomial.aeval (fun j => C (mvPolynomialInProof_218 𝒜 j * mvPolynomialInProof_106 𝒜 ^ (j : ℕ)) * X) τ

def mvPolynomialInProof_213 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  ∑ k ∈ Finset.range ((mvPolynomialInProof_226 𝒜 τ).natDegree + 1),
    (mvPolynomialInProof_226 𝒜 τ).coeff k * (mvPolynomialInProof_106 𝒜 ^ 𝒜.W.natDegree) ^ ((mvPolynomialInProof_226 𝒜 τ).natDegree - k)

theorem derivationEqMvPolynomial_4 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) {u : S}
    (hu : u * derivationInProof_2 c x (mvPolynomialInProof_106 𝒜) = 1) :
    derivationInProof_2 c x (mvPolynomialInProof_213 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (mvPolynomialInProof_226 𝒜 τ).natDegree =
      MvPolynomial.aeval (fun j => derivationInProof_2 c x (mvPolynomialInProof_218 𝒜 j * mvPolynomialInProof_106 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
  have hs : u ^ 𝒜.W.natDegree * derivationInProof_2 c x (mvPolynomialInProof_106 𝒜) ^ 𝒜.W.natDegree = 1 := by rw [← mul_pow, hu, one_pow]
  have h1 := mvPolynomialIdentity_7 (eval₂RingHom (derivationInProof_2 c x) (u ^ 𝒜.W.natDegree))
    (fun j => C (mvPolynomialInProof_218 𝒜 j * mvPolynomialInProof_106 𝒜 ^ (j : ℕ)) * X) τ
  simp only [coe_eval₂RingHom] at h1
  calc derivationInProof_2 c x (mvPolynomialInProof_213 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (mvPolynomialInProof_226 𝒜 τ).natDegree
      = ∑ k ∈ Finset.range ((mvPolynomialInProof_226 𝒜 τ).natDegree + 1),
          derivationInProof_2 c x ((mvPolynomialInProof_226 𝒜 τ).coeff k) * (u ^ 𝒜.W.natDegree) ^ k := by
        rw [mvPolynomialInProof_213, map_sum]
        simp only [map_mul, map_pow]
        exact rangeIdentity_92 _ _ _ _ hs
    _ = (mvPolynomialInProof_226 𝒜 τ).eval₂ (derivationInProof_2 c x) (u ^ 𝒜.W.natDegree) := (eval₂_eq_sum_range _ _).symm
    _ = _ := by
        rw [mvPolynomialInProof_226, h1]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        simp only [Function.comp_apply, eval₂_mul, eval₂_C, eval₂_X]

variable [Fintype φ]

def mvPolynomialInProof_285 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := ∏ f, mvPolynomialInProof_212 (𝒜.β f)

def valuationEqSubring : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  mvPolynomialIdentity_12 γ σ ν 𝒜.D * mvPolynomialInProof_106 𝒜 ^ eeInProof 𝒜 M * mvPolynomialInProof_285 𝒜 * mvPolynomialInProof_213 𝒜 τ

def ackBound (f : φ) : Base 𝒜.W.natDegree M ζ → MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ
  | .inl j => mvPolynomialIdentity_12 γ σ ν 𝒜.D * mvPolynomialInProof_106 𝒜 ^ (eeInProof 𝒜 M - (𝒜.W.natDegree - j)) * mvPolynomialInProof_285 𝒜 * mvPolynomialInProof_213 𝒜 τ *
      mvPolynomialInProof_218 𝒜 j
  | .inr (.inl (some i, j)) => mvPolynomialInProof_106 𝒜 ^ (eeInProof 𝒜 M - j) * mvPolynomialInProof_285 𝒜 * mvPolynomialInProof_213 𝒜 τ *
      mvPolynomialInProof_212 (hasseDeriv j (𝒜.z f i)) * (-mvPolynomialInProof_212 𝒜.W) ^ (j : ℕ)
  | .inr (.inl (none, j)) => mvPolynomialIdentity_12 γ σ ν 𝒜.D * mvPolynomialInProof_106 𝒜 ^ (eeInProof 𝒜 M - j) *
      (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, mvPolynomialInProof_212 (𝒜.β g)) * mvPolynomialInProof_213 𝒜 τ *
      mvPolynomialInProof_212 (hasseDeriv j (𝒜.β f)) * (-mvPolynomialInProof_212 𝒜.W) ^ (j : ℕ)
  | .inr (.inr ()) => mvPolynomialIdentity_12 γ σ ν 𝒜.D * mvPolynomialInProof_106 𝒜 ^ eeInProof 𝒜 M * mvPolynomialInProof_285 𝒜 *
      (mvPolynomialInProof_106 𝒜 ^ 𝒜.W.natDegree) ^ (mvPolynomialInProof_226 𝒜 τ).natDegree

def algebraMapIdentity : UniformlyEncardCondition γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ where
  D := valuationEqSubring 𝒜 M τ
  W := X
  z f w := C (ackBound 𝒜 M τ f w)
  β f := C (mvPolynomialInProof_106 𝒜 ^ eeInProof 𝒜 M * mvPolynomialInProof_285 𝒜 * mvPolynomialInProof_213 𝒜 τ * mvPolynomialInProof_212 (𝒜.β f))
  monic := monic_X

theorem valuesDsimp : ElimInrCondition 𝒜 M τ (algebraMapIdentity 𝒜 M τ) where
  trivial := rfl
  values := by
    intro S _ c x hD
    dsimp only
    have hD' : IsUnit (derivationInProof_2 c x (valuationEqSubring 𝒜 M τ)) := hD
    simp only [valuationEqSubring, map_mul, map_pow] at hD'
    have hIsUnitOfMulIsUnitLeftIdentity := isUnit_of_mul_isUnit_left hD'
    have hDistBound_9 := isUnit_of_mul_isUnit_left hIsUnitOfMulIsUnitLeftIdentity
    have hb := isUnit_of_mul_isUnit_right hIsUnitOfMulIsUnitLeftIdentity
    have hd := isUnit_of_mul_isUnit_left hDistBound_9
    have hw := (isUnit_pow_iff (by unfold eeInProof; omega : eeInProof 𝒜 M ≠ 0)).mp (isUnit_of_mul_isUnit_right hDistBound_9)
    obtain ⟨u, hu⟩ := hw.exists_left_inv
    have logHeightLeFinrank : ∀ a, (a.map (derivationInProof_2 c (x ∘ Sum.map id some))).eval (x (.inr none)) = derivationInProof_2 c x (mvPolynomialInProof_212 a) :=
      fun a => (derivationIdentity_65 c x a).symm
    have hχ : ∀ q, derivationInProof_2 c (x ∘ Sum.map id some) q = derivationInProof_2 c x (mvPolynomialIdentity_12 γ σ ν q) :=
      fun q => (RingHom.congr_fun (derivationIdentity_64 c x) q).symm
    refine ⟨u, ?_, ?_, fun f => ?_⟩
    · rw [derivative_map, logHeightLeFinrank]
      exact hu
    · rw [hχ]
      exact hd
    have hbf : IsUnit (derivationInProof_2 c x (mvPolynomialInProof_212 (𝒜.β f))) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem (fun g => mvPolynomialInProof_212 (𝒜.β g)) (Finset.mem_univ f))) hb
    refine ⟨by rw [logHeightLeFinrank]; exact hbf, fun β hβ => ?_, fun Z hZImpl => ?_⟩
    · have h : derivationInProof_2 c x (valuationEqSubring 𝒜 M τ) * β =
          evalDerivation c x 0 (C (mvPolynomialInProof_106 𝒜 ^ eeInProof 𝒜 M * mvPolynomialInProof_285 𝒜 * mvPolynomialInProof_213 𝒜 τ * mvPolynomialInProof_212 (𝒜.β f))) := hβ
      rw [evalDerivationEqDerivation_2] at h
      simp only [valuationEqSubring, map_mul, map_pow] at h
      rw [hχ, logHeightLeFinrank]
      exact mulIdentity_623 hD' h
    have h : ∀ w, derivationInProof_2 c x (valuationEqSubring 𝒜 M τ) * Z w = derivationInProof_2 c x (ackBound 𝒜 M τ f w) := fun w => by
      have h' : derivationInProof_2 c x (valuationEqSubring 𝒜 M τ) * Z w = evalDerivation c x 0 (C (ackBound 𝒜 M τ f w)) := hZImpl w
      rwa [evalDerivationEqDerivation_2] at h'
    have hY : ∀ j : Fin 𝒜.W.natDegree,
        Z (.inl j) = derivationInProof_2 c x (mvPolynomialInProof_218 𝒜 j) * u ^ (𝒜.W.natDegree - j) := by
      intro j
      have hj := h (.inl j)
      simp only [ackBound, valuationEqSubring, map_mul, map_pow] at hj
      exact zEqPow_2 (by unfold eeInProof; omega) hD' hu hj
    refine ⟨fun j => ?_, fun i j => ?_, fun j => ?_, ?_⟩
    · have hAddLeN := j.isLt
      rw [hY j]
      simp only [hasseDeriv_map, logHeightLeFinrank, mvPolynomialInProof_218, map_mul, map_pow, map_neg, map_one]
      exact powIdentity_338 (by omega)
    · have hJLeM := j.isLt
      have hj := h (.inr (.inl (some i, j)))
      simp only [ackBound, valuationEqSubring, map_mul, map_pow, map_neg] at hj
      simp only [hasseDeriv_map, logHeightLeFinrank, hχ]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact mulEqPow_37 (by unfold eeInProof; omega) hD' hu hj
    · have hJLeM := j.isLt
      have hsplit : derivationInProof_2 c x (mvPolynomialInProof_285 𝒜) =
          derivationInProof_2 c x (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, mvPolynomialInProof_212 (𝒜.β g)) *
            derivationInProof_2 c x (mvPolynomialInProof_212 (𝒜.β f)) := by
        let _ : DecidableEq φ := Classical.decEq φ
        rw [mvPolynomialInProof_285, ← Finset.prod_erase_mul Finset.univ (fun g => mvPolynomialInProof_212 (𝒜.β g)) (Finset.mem_univ f), map_mul]
      have hj := h (.inr (.inl (none, j)))
      simp only [ackBound, valuationEqSubring, map_mul, map_pow, map_neg] at hj
      rw [hsplit] at hj
      have hD2Impl := hD'
      rw [hsplit] at hD2Impl
      simp only [hasseDeriv_map, logHeightLeFinrank]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact mulEqPow_39 (by unfold eeInProof; omega) hD2Impl hu hj
    · have hj := h (.inr (.inr ()))
      simp only [ackBound, valuationEqSubring, map_mul, map_pow] at hj
      have hτ : MvPolynomial.aeval (fun j => Z (.inl j)) τ =
          derivationInProof_2 c x (mvPolynomialInProof_213 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (mvPolynomialInProof_226 𝒜 τ).natDegree := by
        rw [derivationEqMvPolynomial_4 𝒜 τ c x hu]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        have hAddLeN := j.isLt
        rw [hY j, map_mul, map_pow]
        exact powIdentity_318 hu (by omega)
      rw [hτ]
      exact powEqOne_20 hD' hu hj
  ne_zero := by
    intro F _ c x
    dsimp only
    intro hD0 hW hW' hβ hτ
    show derivationInProof_2 c x (valuationEqSubring 𝒜 M τ) ≠ 0
    have hw : derivationInProof_2 c x (mvPolynomialInProof_106 𝒜) ≠ 0 := by
      rw [mvPolynomialInProof_106, derivationIdentity_65, ← derivative_map]
      exact hW'
    have hAlgebraMapCoeff : derivationInProof_2 c x (mvPolynomialInProof_212 𝒜.W) = 0 := by
      rw [derivationIdentity_65]
      exact hW
    obtain ⟨u, hu⟩ : ∃ u, u * derivationInProof_2 c x (mvPolynomialInProof_106 𝒜) = 1 := ⟨_, inv_mul_cancel₀ hw⟩
    have hd1Impl : mvPolynomialInProof_212 (derivative 𝒜.W) = mvPolynomialInProof_106 𝒜 := rfl
    have hY : ∀ j : Fin 𝒜.W.natDegree, derivationInProof_2 c x (mvPolynomialInProof_218 𝒜 j * mvPolynomialInProof_106 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree =
        if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hAddLeN := j.isLt
      split_ifs with hj
      · have h1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have hp : u ^ 𝒜.W.natDegree = u ^ (j : ℕ) * u := by
          rw [← pow_succ]
          congr 1
          omega
        have hq : (u * derivationInProof_2 c x (mvPolynomialInProof_106 𝒜)) ^ ((j : ℕ) + 1) = 1 := by rw [hu, one_pow]
        simp only [mvPolynomialInProof_218, h1, Nat.sub_self, pow_zero, pow_one, hasseDeriv_one, hd1Impl, map_mul, map_pow, map_neg,
          map_one, mul_one]
        linear_combination (-(derivationInProof_2 c x (mvPolynomialInProof_106 𝒜) * derivationInProof_2 c x (mvPolynomialInProof_106 𝒜) ^ (j : ℕ))) * hp - hq
      · have h1 : 𝒜.W.natDegree - (j : ℕ) - 1 ≠ 0 := by omega
        simp only [mvPolynomialInProof_218, map_mul, map_pow, hAlgebraMapCoeff, zero_pow h1, mul_zero, zero_mul]
    have ht : derivationInProof_2 c x (mvPolynomialInProof_213 𝒜 τ) ≠ 0 := by
      intro h0
      have h2 := derivationEqMvPolynomial_4 𝒜 τ c x hu
      rw [h0, zero_mul] at h2
      apply hτ
      calc _ = MvPolynomial.aeval
            (fun j => derivationInProof_2 c x (mvPolynomialInProof_218 𝒜 j * mvPolynomialInProof_106 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
            refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
            exact (hY j).symm
        _ = 0 := h2.symm
    have hb : derivationInProof_2 c x (mvPolynomialInProof_285 𝒜) ≠ 0 := by
      rw [mvPolynomialInProof_285, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun f _ => by rw [derivationIdentity_65]; exact hβ f
    have hd : derivationInProof_2 c x (mvPolynomialIdentity_12 γ σ ν 𝒜.D) ≠ 0 := by
      rw [← RingHom.comp_apply, derivationIdentity_64]
      exact hD0
    simp only [valuationEqSubring, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hw)) hb) ht

end HasseDerivOneHasseDerivMapTheory

theorem valuesDsimp_2 : MvPolynomialNatDegreeCondition_2 := fun _ _ _ _ _ _ _ 𝒜 M τ => ⟨HasseDerivOneHasseDerivMapTheory.algebraMapIdentity 𝒜 M τ, HasseDerivOneHasseDerivMapTheory.valuesDsimp 𝒜 M τ⟩

end Arithmetic.V.UniformlyEncardCondition
