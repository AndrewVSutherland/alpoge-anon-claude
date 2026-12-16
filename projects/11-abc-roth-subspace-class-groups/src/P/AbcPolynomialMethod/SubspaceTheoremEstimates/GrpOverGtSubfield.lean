import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.MvPolynomial2
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic BinaryAevalXLeftTheory

theorem arithmeticRothBound {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * arithmeticRoth_15 N q d t ≤ kappa22 N q d t u ∧
    d * (kappa12 N q d t + arithmeticRoth_15 N q d t) ≤ kappa22 N q d t u ∧
    d * (kappa12 N q d t + kappa14 N q d t + arithmeticRoth_15 N q d t) + d * explicitBounds_38 N (kappa10 N q t) (kappa14 N q d
        t) +
      d * kappa16 N q d t ≤ arithmeticRoth_22 N q d t u ∧
    d * ((N + 1) * kappa16 N q d t) + d * (kappa12 N q d t + kappa16 N q d t) ≤ arithmeticRoth_22 N q d t u ∧
    kappa16 N q d t ≤ kappa22 N q d t u ∧ kappa5 N t ≤ kappa22 N q d t u ∧ 1 ≤ kappa22 N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + kappa10 N q t + kappa5 N t + kappa11 N q d t + kappa12 N q d t +
      kappa13 N q d t + kappa15 N q t +
    kappa14 N q d t + kappa16 N q d t + kappa17 N q d t u + kappa18 N q d t u (d + 1) + kappa19 N q d t u (d +
        1) +
    kappa21 N q d t + kappa20 N q t + 10 := ⟨_, rfl⟩
  have hk : kappa22 N q d t u = S ^ 8 := by rw [hS]; rfl
  have hkkImpl : arithmeticRoth_22 N q d t u = S ^ 8 / 2 := by rw [← hk]; rfl
  have hPowEqLeTrans_10 : 10 ≤ S := by omega
  have hNS : N ≤ S := by omega
  have hdSImpl : d ≤ S := by omega
  have hTS : kappa12 N q d t ≤ S := by omega
  have hDS : kappa14 N q d t ≤ S := by omega
  have hIntermediateFieldEqTop_4 : kappa16 N q d t ≤ S := by omega
  have hmSImpl : kappa10 N q t ≤ S := by omega
  have hrS : kappa5 N t ≤ S := by omega
  have hA1 : 1 ≤ kappa11 N q d t := by unfold kappa11; omega
  have hc2Impl : kappa12 N q d t * (kappa13 N q d t + 1) ≤ kappa17 N q d t u := by
    unfold kappa17
    have h1 : kappa12 N q d t * (kappa13 N q d t + 1) ≤
        2 * kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) + kappa12 N q d t +
          2 * kappa16 N q d t * N := by
      have h1a : kappa13 N q d t ≤ 2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t := by
        have : kappa13 N q d t ≤ kappa11 N q d t * kappa13 N q d t := Nat.le_mul_of_pos_left _ hA1
        rw [mul_assoc]
        omega
      have h1b : kappa12 N q d t * (kappa13 N q d t + 1) ≤
          kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) + kappa12 N q d t := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h1a) _
      have lamInProof_88 : kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) ≤
          2 * kappa12 N q d t * (2 * kappa11 N q d t * kappa13 N q d t + 2 * kappa11 N q d t) := by
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      omega
    have h2 : 1 ≤ d * N * (u + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_left _ h2
  have hbase : kappa12 N q d t * (kappa13 N q d t + 1) + kappa14 N q d t + kappa15 N q t + kappa20 N q t + 4 ≤ S
      := by omega
  have hValuedStrictBound : arithmeticRoth_15 N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have hbdImpl : explicitBounds_38 N (kappa10 N q t) (kappa14 N q d t) ≤ 4 * S * (S + 1) * (S + S + 1) := by
    have e : explicitBounds_39 (kappa10 N q t) (kappa14 N q d t) = kappa16 N q d t := rfl
    unfold explicitBounds_38
    rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hNS) (by omega)) (by omega)
  have hPowEqPowSucc_8 : 10 * S ^ 4 ≤ S ^ 5 := by rw [pow_succ' S 4]; exact Nat.mul_le_mul_right _ hPowEqLeTrans_10
  have hPowEqPowSucc_9 : 10 * S ^ 3 ≤ S ^ 4 := by rw [pow_succ' S 3]; exact Nat.mul_le_mul_right _ hPowEqLeTrans_10
  have hPowEqPowSucc_3 : 10 * S ^ 2 ≤ S ^ 3 := by rw [pow_succ' S 2]; exact Nat.mul_le_mul_right _ hPowEqLeTrans_10
  have hPowEqBy_108 : 1000 * S ^ 5 ≤ S ^ 8 := by
    have h3 : 1000 ≤ S ^ 3 := by simpa using Nat.pow_le_pow_left hPowEqLeTrans_10 3
    calc 1000 * S ^ 5 ≤ S ^ 3 * S ^ 5 := Nat.mul_le_mul_right _ h3
      _ = S ^ 8 := by ring
  have frameInProof_11 : S ≤ S ^ 8 := Nat.le_self_pow (by norm_num) S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk]
    calc d * arithmeticRoth_15 N q d t ≤ S * S ^ 4 := Nat.mul_le_mul hdSImpl hValuedStrictBound
      _ = S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [hPowEqPowSucc_8, hPowEqPowSucc_9, hPowEqPowSucc_3, hPowEqBy_108, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]
    calc d * (kappa12 N q d t + arithmeticRoth_15 N q d t) ≤ S * (S + S ^ 4) := Nat.mul_le_mul hdSImpl (by omega)
      _ = S ^ 2 + S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [hPowEqPowSucc_8, hPowEqPowSucc_9, hPowEqPowSucc_3, hPowEqBy_108, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hkkImpl, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * (kappa12 N q d t + kappa14 N q d t + arithmeticRoth_15 N q d t) ≤ S * (S + S + S ^ 4) :=
      Nat.mul_le_mul hdSImpl (by omega)
    have h2 : d * explicitBounds_38 N (kappa10 N q t) (kappa14 N q d t) ≤ S * (4 * S * (S + 1) * (S + S +
        1)) :=
      Nat.mul_le_mul hdSImpl hbdImpl
    have h3 : d * kappa16 N q d t ≤ S * S := Nat.mul_le_mul hdSImpl hIntermediateFieldEqTop_4
    have e : (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 =
        2 * S ^ 5 + 16 * S ^ 4 + 24 * S ^ 3 + 14 * S ^ 2 := by ring
    calc _ ≤ (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 :=
          Nat.mul_le_mul_right 2 (add_le_add (add_le_add h1 h2) h3)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [hPowEqPowSucc_8, hPowEqPowSucc_9, hPowEqPowSucc_3, hPowEqBy_108, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hkkImpl, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * ((N + 1) * kappa16 N q d t) ≤ S * ((S + 1) * S) :=
      Nat.mul_le_mul hdSImpl (Nat.mul_le_mul (by omega) hIntermediateFieldEqTop_4)
    have h2 : d * (kappa12 N q d t + kappa16 N q d t) ≤ S * (S + S) := Nat.mul_le_mul hdSImpl (by omega)
    have e : (S * ((S + 1) * S) + S * (S + S)) * 2 = 2 * S ^ 3 + 6 * S ^ 2 := by ring
    calc _ ≤ (S * ((S + 1) * S) + S * (S + S)) * 2 := Nat.mul_le_mul_right 2 (add_le_add h1 h2)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [hPowEqPowSucc_8, hPowEqPowSucc_9, hPowEqPowSucc_3, hPowEqBy_108, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]; exact hIntermediateFieldEqTop_4.trans frameInProof_11
  · rw [hk]; exact hrS.trans frameInProof_11
  · rw [hk]; exact (by omega : 1 ≤ S).trans frameInProof_11

section depInProof_153
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

omit [Fact p.Prime] in
private theorem grpOverIdentity_5 {K : Type} [Field K] {κ : Type} (dep : κ → ℕ) (c : K) : grpOver p dep K (C
    c) = C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

private theorem renameGtMvPolynomial {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : InrCarrierCarrier N q d (kappa5 N t) => (l, i)) (mvPolynomialInProof_134 (N := N) (q := q) (d := d) (r₁
        := kappa5 N t) R j)) =
      mvPolynomialInProof_38 K (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j := by
  rw [mvPolynomialInProof_134, mvPolynomialInProof_38, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one,
      AlgHom.map_det,
    RingHom.map_det]
  congr 2
  ext b i'
  simp

theorem grpOverMemSubmodule_4 (hbrImpl : PrimeWittVectorCondition_10) (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (hk : 1 ≤ kappa22 N q d t u) :
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (C (M₀ :
            ResidueGeometry.PrimeFieldClosure p) * mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N
                t)), i)) j₁ -
            X (InrCarrierCarrier.g, i) * X (InrCarrierCarrier.a, i)) ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
              (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) ∧
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (C (M₀ :
            ResidueGeometry.PrimeFieldClosure p) * (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N
                t)), i)) j₂ +
            C (jjImpl : ResidueGeometry.PrimeFieldClosure p) * mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d
                (kappa5 N t)), i)) j₁) - X (InrCarrierCarrier.g, i) * X (InrCarrierCarrier.comapIdentity, i)) ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10
                    N q t + 1) (kappa22 N q d t u)
              (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) := by
  have key := fun x => hbrImpl N q d t u p R σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ x i hk
  constructor
  · convert key (.inr (.inr (.inr (.inr 1)))) using 2
    simp [mvPolynomialInProof_40, mvPolynomialInProof_65, renameGtMvPolynomial]
  · convert key (.inr (.inr (.inr (.inr 2)))) using 2
    simp [mvPolynomialInProof_40, mvPolynomialInProof_65, renameGtMvPolynomial]

end depInProof_153

section depInProof_155
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem grpOverGtSubfield (hN : 2 ≤ N) (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin
        N) (i : Fin d)
    (hr1 : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (C (M₀
        : (ResidueGeometry.PrimeFieldClosure p)) * mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N
            t)), i)) j₁ - X (InrCarrierCarrier.g, i) * X (InrCarrierCarrier.a, i)) ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t +
                1) (kappa22 N q d t u)
          (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)))
    (hr2Impl : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (C (M₀
        : (ResidueGeometry.PrimeFieldClosure p)) * (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5
            N t)), i)) j₂ + C (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) * mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y
                b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁) -
        X (InrCarrierCarrier.g, i) * X (InrCarrierCarrier.comapIdentity, i)) ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)))
    (h : MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g,
            i)) ^ δ *
            aeval ![grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X
                (InrCarrierCarrier.a, i)), grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t +
                    1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.comapIdentity, i))] (mvPolynomialInProof_46 (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) h) -
      C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) ^ δ * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t +
          1) (ResidueGeometry.PrimeFieldClosure p) (aeval ![mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q
              d (kappa5 N t)), i)) j₁, mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d
                  (kappa5 N t)), i)) j₂] h) ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) * submoduleDep p (fun _ : InrCarrierCarrier N q d
              (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1 (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, grpOverIdentity_5] at hr1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, grpOverIdentity_5, grpOverIdentity_5] at hr2Impl
  have evalIdentity : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (aeval
      ![mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁, mvPolynomialInProof_38
          (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂] h) =
      aeval ![grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38
          (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)),
              i)) j₁), grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t +
                  1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q
                      d (kappa5 N t)), i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
        (ResidueGeometry.PrimeFieldClosure p) ((![mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N
            t)), i)) j₁, mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)),
                i)) j₂] : Fin 2 → MvPolynomial _ (ResidueGeometry.PrimeFieldClosure p)) j)) =
        ![grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38
            (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)),
                i)) j₁), grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t +
                    1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N
                        q d (kappa5 N t)), i)) j₂)] := by
      funext j
      fin_cases j <;> rfl
    rw [e]
  rw [aevalIdentity_84, evalIdentity, ← aevalEqAlgebraMap_3 hh, ← aevalEqAlgebraMap_3 hh]
  have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
    have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
    linarith
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hX1 : ∀ l, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure
      p) (X l) ∈ submoduleDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure
          p) 1 1 :=
              fun l => BinaryAevalXLeftTheory.depMembership_4 (p := p) (K := (ResidueGeometry.PrimeFieldClosure p)) (kappa10 N q t) l
  refine xMemDep _ (aevalMemDep_2 (b := 0) (c := (N : ℝ) + 1) _ _ _ (by
      positivity) ?_ ?_ ?_ h
    hh.totalDegree_le) (by simp)
  · intro j
    fin_cases j
    · refine xMemDep_2 _ le_rfl ?_
      show grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X
          (InrCarrierCarrier.g, i)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t +
              1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i)) -
        C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t +
            1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d
                (kappa5 N t)), i)) j₁) ∈ _
      have e : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X
          (InrCarrierCarrier.g, i)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t +
              1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i)) -
          C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t +
              1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d
                  (kappa5 N t)), i)) j₁) =
          -(C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t
              + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d
                  (kappa5 N t)), i)) j₁) - grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t
                      + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t)
                          × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i))) := by
        ring
      rw [e]
      exact neg_mem hr1
    · refine xMemDep_2 _ le_rfl ?_
      show grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X
          (InrCarrierCarrier.g, i)) * (grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
              (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.comapIdentity, i)) -
          algebraMap (ResidueGeometry.PrimeFieldClosure p) _ (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5
              N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i))) -
        C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t +
            1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d
                (kappa5 N t)), i)) j₂) ∈ _
      have e : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X
          (InrCarrierCarrier.g, i)) * (grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
              (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.comapIdentity, i)) -
          algebraMap (ResidueGeometry.PrimeFieldClosure p) _ (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5
              N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i))) -
          C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t +
              1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d
                  (kappa5 N t)), i)) j₂) =
          -(C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * (grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t
              + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d
                  (kappa5 N t)), i)) j₂) + C (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d
                      (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p)
                          (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁)) -
            grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X
                    (InrCarrierCarrier.g, i)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t +
                        1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.comapIdentity, i))) +
          (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) • (C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N
                   t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' =>
                       ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁) -
            grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X
                    (InrCarrierCarrier.g, i)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t +
                        1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem hr2Impl) (Submodule.smul_mem _ _ hr1)
  · intro j
    fin_cases j
    · show grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X
        (InrCarrierCarrier.g, i)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t +
            1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i)) ∈ _
      exact qMemDep_2 (mulMemDep (hX1 _) (hX1 _)) (by linarith)
    · show grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X
        (InrCarrierCarrier.g, i)) * (grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
            (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.comapIdentity, i)) -
          algebraMap (ResidueGeometry.PrimeFieldClosure p) _ (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5
              N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i))) ∈ _
      rw [← Algebra.smul_def]
      exact qMemDep_2 (mulMemDep (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _)))) (by
          linarith)
  · intro j
    fin_cases j
    · show C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t +
        1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N
            t)), i)) j₁) ∈ _
      exact qMemDep_2 (mulMemDep (depMembership_5 le_rfl _) (grpOverMemSubmoduleDep_4 (kappa10 N q t) N _ j₁)) (by
          linarith)
    · show C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t +
        1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N
            t)), i)) j₂) ∈ _
      exact qMemDep_2 (mulMemDep (depMembership_5 le_rfl _) (grpOverMemSubmoduleDep_4 (kappa10 N q t) N _ j₂)) (by
          linarith)

end depInProof_155

end ExplicitBounds.SubspaceTheorem
