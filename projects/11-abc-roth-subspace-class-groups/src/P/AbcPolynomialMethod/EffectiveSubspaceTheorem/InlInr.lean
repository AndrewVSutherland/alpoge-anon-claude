import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ArithmeticRothCondition
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {σ : Type} {m : ℕ} {K : Type} [Field K] {ω : σ → ℝ}

private theorem grpOverMemSubmoduleDep_10 (l : σ) {b : ℝ} (hb : ω l ≤ b) :
    grpOver p (fun _ : σ => m + 1) K (X l) ∈ submoduleDep p (fun _ : σ => m + 1) K ω b := by
  have e : grpOver p (fun _ : σ => m + 1) K (X l) =
      monomial (Finsupp.single (⟨(l, 0), Nat.succ_pos m⟩ : elimInr fun _ : σ => m + 1) (p ^ m)) 1 := by
    rw [grpOver, aeval_X, ← X_pow_eq_monomial]
    simp only [aevalIdentity, WittVector.coeff_mk]
    first
      | (rw [dif_pos (Nat.succ_pos m)]; first | rfl | simp)
      | rfl
      | simp
  rw [e]
  refine depIffSupport.2 fun x hx => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hx)]
  refine le_trans (le_of_eq ?_) hb
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine (SigDepTheory.finsuppEqMul (p := p) (ω := ω) _ _).trans ?_
  show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1))) = ω l
  rw [zero_add, pow_one, Nat.cast_pow, pow_succ]
  field_simp

private theorem depMembership_8 : (1 : idealMvPowerSeries K fun _ : σ => m + 1) ∈ submoduleDep p (fun _ : σ => m +
    1) K ω 0 := by
  refine depIffSupport.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [asIdealEqP]

private theorem powMemDep_6 {Q : idealMvPowerSeries K fun _ : σ => m + 1} {a : ℝ} (hQ : Q ∈ submoduleDep p (fun _ : σ =>
    m + 1) K ω a)
    (n : ℕ) : Q ^ n ∈ submoduleDep p (fun _ : σ => m + 1) K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact depMembership_8
  | succ n ih =>
    rw [pow_succ]
    have h := mulMemDep ih hQ
    have e : (n : ℝ) * a + a = ((n + 1 : ℕ) : ℝ) * a := by push_cast; ring
    rwa [e] at h

private theorem prodMemSubmoduleDep_10 {ι : Type} (s : Finset ι) (f : ι → idealMvPowerSeries K fun _ : σ => m + 1) (a : ι
    → ℝ)
    (h : ∀ i ∈ s, f i ∈ submoduleDep p (fun _ : σ => m + 1) K ω (a i)) :
    ∏ i ∈ s, f i ∈ submoduleDep p (fun _ : σ => m + 1) K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact depMembership_8
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulMemDep (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem
        hj))

end degrees

private theorem grpOverMemSubmoduleDep_11 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m d : ℕ} {ι : Type}
    (ω : ι × Fin d → ℝ) (u v : ι) (T κ : ℕ) {b : ℝ}
    (hb : ∑ i : Fin d, ((T : ℝ) * ω (u, i) + κ * ω (v, i)) ≤ b) :
    grpOver p (fun _ : ι × Fin d => m + 1) K (∏ i : Fin d, X (u, i) ^ T * X (v, i) ^ κ) ∈
      submoduleDep p (fun _ : ι × Fin d => m + 1) K ω b := by
  rw [map_prod]
  have h := prodMemSubmoduleDep_10 (p := p) (K := K) (m := m) (ω := ω) Finset.univ
    (fun i : Fin d => grpOver p (fun _ : ι × Fin d => m + 1) K (X (u, i) ^ T * X (v, i) ^ κ))
    (fun i => (T : ℝ) * ω (u, i) + κ * ω (v, i)) fun i _ => by
      rw [map_mul, map_pow, map_pow]
      exact mulMemDep (powMemDep_6 (grpOverMemSubmoduleDep_10 _ le_rfl) T) (powMemDep_6
          (grpOverMemSubmoduleDep_10 _ le_rfl) κ)
  exact depIffSupport.2 fun x hx => (depIffSupport.1 h x hx).trans hb

section addLtCard
variable (N q d t u : ℕ)

theorem arithmeticRothEq_2 : ∀ j, arithmeticRoth_33 d (kappa16 N q d t) (kappa19 N q d t u) j = kappa18 N q d t u j
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    rw [arithmeticRoth_33, kappa18, arithmeticRothEq_2 (j + 1)]
    rfl

theorem oneBound_92 : 1 ≤ kappa22 N q d t u := by
  unfold kappa22
  exact Nat.one_le_pow _ _ (by omega)

private theorem addBound_340 (hd : 1 ≤ d) :
    N * (kappa9 N q t + kappa8 N q) ≤ kappa11 N q d t ∧ d * N ≤ kappa11 N q d t ∧ 1 ≤ kappa9 N q t + kappa8 N q := by
  have hs : 1 ≤ kappa8 N q := by unfold kappa8; omega
  refine ⟨?_, ?_, by omega⟩
  swap
  · have a2 : d * N ≤ d * N ^ 2 := Nat.mul_le_mul_left d (Nat.le_self_pow (by norm_num) N)
    have a3 : d * N ^ 2 * 1 ≤ d * N ^ 2 * (2 * (kappa9 N q t + kappa8 N
        q)) := Nat.mul_le_mul_left _ (by omega)
    have e : d * N ^ 2 * (2 * (kappa9 N q t + kappa8 N q)) = 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N
        q) := by ring
    unfold kappa11
    omega
  unfold kappa11
  have h1 : N ≤ 2 * d * N ^ 2 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  have := Nat.mul_le_mul_right (kappa9 N q t + kappa8 N q) h1
  omega

theorem valueNonneg_229 (hd : 1 ≤ d) (c : Fin d → Fin N → ℝ) (h' : ℝ)
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) (hh : 0 ≤ h') (x : InrCarrierCarrier N q d (kappa5 N t)) :
    0 ≤ inlInr_10 N q d t c h' x := by
  obtain ⟨hA, hdA, hls⟩ := addBound_340 N q d t hd
  have hA' : (N : ℝ) * (kappa9 N q t + kappa8 N q) ≤ kappa11 N q d t := by exact_mod_cast hA
  have hLiftKaehlerDifferentialIdentity : (d : ℝ) * N ≤ kappa11 N q d t := by exact_mod_cast hdA
  have hAddIdentity_26 : (1 : ℝ) ≤ kappa9 N q t + kappa8 N q := by exact_mod_cast hls
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have inlInr : (0 : ℝ) ≤ N := by positivity
  have he : (0 : ℝ) ≤ 1 / (2 * kappa13 N q d t) := by positivity
  have hl : (0 : ℝ) ≤ kappa9 N q t := by positivity
  have hs : (0 : ℝ) ≤ kappa8 N q := by positivity
  rcases x with _ | _ | ⟨ρ, i, b⟩ | ρ | _ | _ | _ | k
  · simp only [inlInr_10]; norm_num
  · simp only [inlInr_10]; positivity
  · simp only [inlInr_10]
    have h1 := (hc ρ i).1
    have h2 : (2 * d * N : ℝ) ≤ 2 * kappa11 N q d t := by nlinarith
    linarith
  · simp only [inlInr_10]
    have hsum : ∑ i, c ρ i ≤ N := by
      calc ∑ i, c ρ i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hc ρ i).2
        _ = N := by simp
    have h1 : (kappa9 N q t : ℝ) * ∑ i, c ρ i ≤ kappa9 N q t * N := mul_le_mul_of_nonneg_left hsum hl
    nlinarith
  · simp only [inlInr_10]; positivity
  · simp only [inlInr_10]; positivity
  · simp only [inlInr_10]; positivity
  · fin_cases k <;> simp [inlInr_10] <;> positivity

end addLtCard

theorem grpOverMemSubmodule_6 (hR : PrimeWittVectorCondition_10) (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) (R :
    Type) [CommRing R]
    (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15
        : Fin d → Fin q)
    (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
            (X (InrCarrierCarrier.submoduleInProof_50, i) * X (InrCarrierCarrier.a, i) + X (InrCarrierCarrier.tendstoAtTop, i) * X (InrCarrierCarrier.comapIdentity, i) - C (M₀ : ResidueGeometry.PrimeFieldClosure
                p)) ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
        (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) := by
  have h := hR N q d t u p R σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (.inr (.inr (.inr (.inr 3)))) i (oneBound_92 N q
      d t u)
  have hx : mvPolynomialInProof_40 N q d t R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (.inr (.inr (.inr (.inr 3)))) =
      X InrCarrierCarrier.submoduleInProof_50 * X InrCarrierCarrier.a + X InrCarrierCarrier.tendstoAtTop * X InrCarrierCarrier.comapIdentity - C (M₀ : R) := rfl
  rw [hx] at h
  simpa only [map_sub, map_add, map_mul, rename_X, map_X, rename_C, map_C, RingHom.coe_comp,
      Function.comp_apply,
    map_intCast] using h

theorem inlInr_52 : ArithmeticRothCondition_29 := by
  intro hS hC hquotInProof_2 hR N q d t u hN hd p _ hp R _ σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ hjj hj hM hOneBound_23 hdetImpl c h' hc hh
  obtain ⟨h, δ, hDegrees, hF⟩ := hS N q d t u hN hd p hp R σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ hjj hj hM hOneBound_23 hdetImpl c h'
      hc hh
  obtain ⟨hkkImpl, hk⟩ := hquotInProof_2 N q d t u hN hd
  have hwa : inlInr_10 N q d t c h' InrCarrierCarrier.a = (1 + 1 / (4 * d)) * h' := rfl
  have hwc : inlInr_10 N q d t c h' InrCarrierCarrier.comapIdentity = (1 + 1 / (4 * d)) * h' := rfl
  have hInlInrIdentity_2 : inlInr_10 N q d t c h' InrCarrierCarrier.maxLeRange =
      (2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t := rfl
  have hMem_25 : inlInr_10 N q d t c h' InrCarrierCarrier.g = N := rfl
  obtain ⟨ex, hex⟩ := hC p (InrCarrierCarrier N q d (kappa5 N t)) (InrCarrierCarrier_2 N q d (kappa5 N t)) d (kappa10 N q t) (kappa22 N q
      d t u)
    (arithmeticRoth_22 N q d t u) (kappa16 N q d t) (d * (kappa12 N q d t + kappa16 N q d t))
    (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) comapIdentity_9 (inlInr_10 N q d t c h') (arithmeticRoth_5 N q
        d t u h')
    (arithmeticRoth_6 N q d t u) (kappa19 N q d t u) InrCarrierCarrier.a InrCarrierCarrier.comapIdentity InrCarrierCarrier.submoduleInProof_50 InrCarrierCarrier.tendstoAtTop M₀ (subfieldInProof_40 p N q d t)
    (d * (kappa12 N q d t * ((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d
        t) +
      kappa16 N q d t * N)) h δ hd (by simp [InrCarrierCarrier.a, InrCarrierCarrier.comapIdentity, InrCarrierCarrier.ackMembership]) hOneBound_23
    (valueNonneg_229 N q d t hd c h' hc hh)
    (fun j hj1 _ => by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine ⟨rfl, rfl, ?_⟩
      rw [hwa, hwc, max_self, arithmeticRothEq_2]
      exact le_rfl)
    (by rw [arithmeticRothEq_2]; exact hkkImpl) hk
    (fun i => grpOverMemSubmodule_6 hR p N q d t u R σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i) hDegrees
    (grpOverMemSubmoduleDep_11 _ _ _ _ _ (by
      simp only [Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      push_cast
      exact le_rfl))
    (grpOverMemSubmoduleDep_11 _ _ _ _ _ (by
      simp only [hInlInrIdentity_2, hMem_25, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_rfl))
    hF
  refine ⟨ex, ?_⟩
  rw [Finset.prod_mul_distrib, map_mul]
  exact hex

end ExplicitBounds.SubspaceTheorem
