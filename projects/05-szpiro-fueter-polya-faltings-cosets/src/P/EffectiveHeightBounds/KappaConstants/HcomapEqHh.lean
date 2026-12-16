module
public import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.MvPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic BinaryAevalXLeftTheory

private theorem arithmeticRothBound {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * arithmeticRoth_15 N q d t ≤ kappa22 N q d t u ∧
    d * (kappa12 N q d t + arithmeticRoth_15 N q d t) ≤ kappa22 N q d t u ∧
    d * (kappa12 N q d t + kappa14 N q d t + arithmeticRoth_15 N q d t) + d * arithmeticRoth_69 N (kappa10 N q t) (kappa14 N q d t) +
      d * kappa16 N q d t ≤ arithmeticRoth_22 N q d t u ∧
    d * ((N + 1) * kappa16 N q d t) + d * (kappa12 N q d t + kappa16 N q d t) ≤ arithmeticRoth_22 N q d t u ∧
    kappa16 N q d t ≤ kappa22 N q d t u ∧ kappa5 N t ≤ kappa22 N q d t u ∧ 1 ≤ kappa22 N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + kappa10 N q t + kappa5 N t + kappa11 N q d t + kappa12 N q d t + kappa13 N q d t + kappa15 N q t +
    kappa14 N q d t + kappa16 N q d t + kappa17 N q d t u + kappa18 N q d t u (d + 1) + kappa19 N q d t u (d + 1) +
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
  have hbase : kappa12 N q d t * (kappa13 N q d t + 1) + kappa14 N q d t + kappa15 N q t + kappa20 N q t + 4 ≤ S := by omega
  have hValuedStrictBound : arithmeticRoth_15 N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have hbdImpl : arithmeticRoth_69 N (kappa10 N q t) (kappa14 N q d t) ≤ 4 * S * (S + 1) * (S + S + 1) := by
    have e : kappa2 (kappa10 N q t) (kappa14 N q d t) = kappa16 N q d t := rfl
    unfold arithmeticRoth_69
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
    have h2 : d * arithmeticRoth_69 N (kappa10 N q t) (kappa14 N q d t) ≤ S * (4 * S * (S + 1) * (S + S + 1)) :=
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

private theorem grpOverIdentity_5 {K : Type} [Field K] {κ : Type} (dep : κ → ℕ) (c : K) : grpOver p dep K (C c) = C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

private theorem renameGtMvPolynomial {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : InrCarrierCarrier N q d (kappa5 N t) => (l, i)) (mvPolynomialInProof_134 (N := N) (q := q) (d := d) (r₁ := kappa5 N t) R j)) =
      mvPolynomialInProof_38 K (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j := by
  rw [mvPolynomialInProof_134, mvPolynomialInProof_38, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one, AlgHom.map_det,
    RingHom.map_det]
  congr 2
  ext b i'
  simp

private theorem grpOverMemSubmodule_4 (hbrImpl : PrimeWittVectorCondition_10) (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (hk : 1 ≤ kappa22 N q d t u) :
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (C (M₀ : ResidueGeometry.PrimeFieldClosure p) * mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁ -
            X (InrCarrierCarrier.g, i) * X (InrCarrierCarrier.a, i)) ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
              (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) ∧
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (C (M₀ : ResidueGeometry.PrimeFieldClosure p) * (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂ +
            C (jjImpl : ResidueGeometry.PrimeFieldClosure p) * mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁) - X (InrCarrierCarrier.g, i) * X (InrCarrierCarrier.comapIdentity, i)) ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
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

private theorem grpOverGtSubfield (hN : 2 ≤ N) (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (hr1 : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁ - X (InrCarrierCarrier.g, i) * X (InrCarrierCarrier.a, i)) ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)))
    (hr2Impl : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂ + C (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) * mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁) -
        X (InrCarrierCarrier.g, i) * X (InrCarrierCarrier.comapIdentity, i)) ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)))
    (h : MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) ^ δ *
            aeval ![grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i)), grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.comapIdentity, i))] (mvPolynomialInProof_46 (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) h) -
      C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) ^ δ * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (aeval ![mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁, mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂] h) ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) * submoduleDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1 (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, grpOverIdentity_5] at hr1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, grpOverIdentity_5, grpOverIdentity_5] at hr2Impl
  have evalIdentity : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (aeval ![mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁, mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂] h) =
      aeval ![grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁), grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) ((![mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁, mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂] : Fin 2 → MvPolynomial _ (ResidueGeometry.PrimeFieldClosure p)) j)) =
        ![grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁), grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂)] := by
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
  have hX1 : ∀ l, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X l) ∈ submoduleDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1 1 := fun l => depMembership_4 (p := p) (K := (ResidueGeometry.PrimeFieldClosure p)) (kappa10 N q t) l
  refine xMemDep _ (aevalMemDep_2 (b := 0) (c := (N : ℝ) + 1) _ _ _ (by positivity) ?_ ?_ ?_ h
    hh.totalDegree_le) (by simp)
  · intro j
    fin_cases j
    · refine xMemDep_2 _ le_rfl ?_
      show grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i)) -
        C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁) ∈ _
      have e : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i)) -
          C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁) =
          -(C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁) - grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i))) := by
        ring
      rw [e]
      exact neg_mem hr1
    · refine xMemDep_2 _ le_rfl ?_
      show grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) * (grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.comapIdentity, i)) -
          algebraMap (ResidueGeometry.PrimeFieldClosure p) _ (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i))) -
        C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂) ∈ _
      have e : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) * (grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.comapIdentity, i)) -
          algebraMap (ResidueGeometry.PrimeFieldClosure p) _ (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i))) -
          C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂) =
          -(C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * (grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂) + C (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁)) -
            grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.comapIdentity, i))) +
          (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) • (C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁) -
            grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem hr2Impl) (Submodule.smul_mem _ _ hr1)
  · intro j
    fin_cases j
    · show grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i)) ∈ _
      exact qMemDep_2 (mulMemDep (hX1 _) (hX1 _)) (by linarith)
    · show grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) * (grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.comapIdentity, i)) -
          algebraMap (ResidueGeometry.PrimeFieldClosure p) _ (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i))) ∈ _
      rw [← Algebra.smul_def]
      exact qMemDep_2 (mulMemDep (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _)))) (by linarith)
  · intro j
    fin_cases j
    · show C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁) ∈ _
      exact qMemDep_2 (mulMemDep (depMembership_5 le_rfl _) (grpOverMemSubmoduleDep_4 (kappa10 N q t) N _ j₁)) (by linarith)
    · show C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂) ∈ _
      exact qMemDep_2 (mulMemDep (depMembership_5 le_rfl _) (grpOverMemSubmoduleDep_4 (kappa10 N q t) N _ j₂)) (by linarith)

end depInProof_155

private theorem qMemDep_4 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}
    {x y : ℝ} {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep_3 p dep K ω x) (h : y ≤ x) : Q ∈ submoduleDep_3 p dep K ω y :=
  depIffSupport_3.2 fun a ha => h.trans (depIffSupport_3.1 hQ a ha)

private theorem qMemSubmodule_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m N : ℕ} {x y : ℝ}
    {Q : idealMvPowerSeries K fun _ : Fin (N + 1) => m + 1} (hQ : Q ∈ submoduleInProof_130 p K m N x) (h : y ≤ x) : Q ∈ submoduleInProof_130 p K m N y := by
  rw [submoduleInProof_130, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => h.trans (hQ ha)

private theorem detNeZero_30 {p : ℕ} [Fact p.Prime] {N q d : ℕ} {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (i : Fin d)
    (f : Fin q) (h : (σ i (B f).det).coeff 0 ≠ 0) : (matrixWittVector p N q d σ B i f).det.coeff 0 ≠ 0 := by
  have hu : IsUnit (σ i (B f).det) := WittVector.isUnit_of_coeff_zero_ne_zero _ h
  have e1 : ((B f).map (σ i)).det = σ i (B f).det := (RingHom.map_det (σ i) (B f)).symm
  rw [matrixWittVector, Matrix.det_nonsing_inv, e1, ← hu.unit_spec, Ring.inverse_unit]
  intro h0
  have e2 := congrArg (fun w : WittVector p (ResidueGeometry.PrimeFieldClosure p) => w.coeff 0) (Units.mul_inv hu.unit)
  simp only [WittVector.mul_coeff_zero, h0, mul_zero, WittVector.one_coeff_zero] at e2
  exact zero_ne_one e2

private theorem grpOverEqAeval_2 {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {K : Type} [Field K]
    (f : Fin 2 → MvPolynomial ι K) (h : MvPolynomial (Fin 2) K) :
    grpOver p dep K (aeval f h) = aeval (fun j => grpOver p dep K (f j)) h := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem subfieldMemSubmoduleSubfield {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R] (hN : 2 ≤ N)
    (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q)
    (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) (integerInProof_17 : PrimeWittVectorCondition_10)
    (hk1Impl : 1 ≤ kappa22 N q d t u) (h : Fin d → MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)) (δ : Fin d → ℕ)
    (hhom : ∀ i, (h i).IsHomogeneous (δ i)) (hle : ∀ i, δ i ≤ kappa16 N q d t) {δ₁ : ℝ}
    (hkeyImpl : ∏ i, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.maxLeRange, i)) ^ kappa12 N q d t * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (aeval ![mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁, mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂] (h i)) ∈
      (submoduleSubfield_14 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u) (mvPolynomialInProof_40 N q d t R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂)
          (inlInr_10 N q d t c h') (arithmeticRoth_5 N q d t u h') (arithmeticRoth_6 N q d t u) 1 ⊔ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))) * submoduleDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1 δ₁) :
    subfieldInProof_40 p N q d t * subfieldInProof_60 p N q d t (fun i => mvPolynomialInProof_46 (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) (h i)) ∈
      (submoduleSubfield_14 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u) (mvPolynomialInProof_40 N q d t R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂)
          (inlInr_10 N q d t c h') (arithmeticRoth_5 N q d t u h') (arithmeticRoth_6 N q d t u) 1 ⊔ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))) * submoduleDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1
        (max (δ₁ + d * kappa16 N q d t) (0 + d * ((N + 1) * kappa16 N q d t) + d * (kappa12 N q d t + kappa16 N q d t))) := by
  classical
  have pairInProof_27 := fun i => grpOverMemSubmodule_4 integerInProof_17 σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i hk1Impl
  have hX1 : ∀ l, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X l) ∈ submoduleDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1 1 := fun l => depMembership_4 (p := p) (K := (ResidueGeometry.PrimeFieldClosure p)) (kappa10 N q t) l
  have hValueNonneg_22 : (0 : ℝ) ≤ kappa16 N q d t := Nat.cast_nonneg _
  have hT0Impl : (0 : ℝ) ≤ kappa12 N q d t := Nat.cast_nonneg _
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hMulBound_30 : ∀ i, (δ i : ℝ) ≤ kappa16 N q d t := fun i => by exact_mod_cast hle i
  have mvPolynomialInProof_12 : subfieldInProof_40 p N q d t = ∏ i, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.maxLeRange, i)) ^ kappa12 N q d t * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) ^ kappa16 N q d t := by
    simp only [subfieldInProof_40, map_prod, map_mul, map_pow]
  have ePImpl : subfieldInProof_60 p N q d t (fun i => mvPolynomialInProof_46 (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) (h i)) =
      ∏ i, aeval (fun j => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) ((![X (InrCarrierCarrier.a, i), X (InrCarrierCarrier.comapIdentity, i)] : Fin 2 → MvPolynomial _ (ResidueGeometry.PrimeFieldClosure p)) j))
        (mvPolynomialInProof_46 (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) (h i)) := by
    simp only [subfieldInProof_60, map_prod, grpOverEqAeval_2]
  have eA : ∀ i, (fun j => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) ((![X (InrCarrierCarrier.a, i), X (InrCarrierCarrier.comapIdentity, i)] : Fin 2 → MvPolynomial _ (ResidueGeometry.PrimeFieldClosure p)) j)) =
      ![grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i)), grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.comapIdentity, i))] := by
    intro i; funext j; fin_cases j <;> rfl
  simp only [eA] at ePImpl
  rw [mvPolynomialInProof_12, ePImpl, ← Finset.prod_mul_distrib]
  have eT : ∀ i, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.maxLeRange, i)) ^ kappa12 N q d t * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) ^ kappa16 N q d t *
      aeval ![grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i)), grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.comapIdentity, i))] (mvPolynomialInProof_46 (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) (h i)) =
      (grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.maxLeRange, i)) ^ kappa12 N q d t * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) ^ (kappa16 N q d t - δ i)) *
      (grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) ^ δ i *
        aeval ![grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i)), grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.comapIdentity, i))] (mvPolynomialInProof_46 (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) (h i))) := by
    intro i
    have e : grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) ^ kappa16 N q d t =
        grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) ^ (kappa16 N q d t - δ i) * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) ^ δ i := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [e]; ring
  rw [Finset.prod_congr rfl fun i _ => eT i, Finset.prod_mul_distrib]
  set α : Fin d → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1 := fun i => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) ^ δ i *
    aeval ![grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i)), grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.comapIdentity, i))] (mvPolynomialInProof_46 (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) (h i)) with hα
  set β : Fin d → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1 := fun i => C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) ^ δ i *
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (aeval ![mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁, mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂] (h i)) with hβ
  set colIdentityMemValuationSubring : Fin d → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1 := fun i => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.maxLeRange, i)) ^ kappa12 N q d t *
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) ^ (kappa16 N q d t - δ i) with hP1
  have hMvPolynomialIdentity_22 : ∀ i, α i ∈ submoduleDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1 (((N : ℝ) + 1) * kappa16 N q d t) := by
    intro i
    have h1 := aevalMemDep (p := p) (ω := 1) ![grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.a, i)), grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.comapIdentity, i))]
      zero_le_one (fun j => by fin_cases j <;> exact hX1 _) (mvPolynomialInProof_46 (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) (h i))
      (mvPolynomialIsHomogeneous_5 _ (hhom i)).totalDegree_le
    refine qMemDep_2 (mulMemDep (grpOverMemSubmoduleDep_5 (kappa10 N q t) _ (δ i)) h1) ?_
    nlinarith [hMulBound_30 i, Nat.cast_nonneg (α := ℝ) (δ i)]
  have hSqrtBound_3 : ∀ i, β i ∈ submoduleDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1 (((N : ℝ) + 1) * kappa16 N q d t) := by
    intro i
    have h1 := aevalMemDep (p := p) (ω := 1) (fun j => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) ((![mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁, mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂] :
      Fin 2 → MvPolynomial _ (ResidueGeometry.PrimeFieldClosure p)) j)) (Nat.cast_nonneg (N - 1)) (fun j => by
        fin_cases j
        · show grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁) ∈ _
          exact grpOverMemSubmoduleDep_4 (p := p) (K := (ResidueGeometry.PrimeFieldClosure p)) (kappa10 N q t) N _ j₁
        · show grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂) ∈ _
          exact grpOverMemSubmoduleDep_4 (p := p) (K := (ResidueGeometry.PrimeFieldClosure p)) (kappa10 N q t) N _ j₂) (h i) (hhom i).totalDegree_le
    rw [← grpOverEqAeval_2] at h1
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
      linarith
    refine qMemDep_2 (mulMemDep (powMemDep (depMembership_5 le_rfl (M₀ : (ResidueGeometry.PrimeFieldClosure p))) (δ i)) h1) ?_
    have : (δ i : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ kappa16 N q d t * ((N : ℝ) + 1) :=
      mul_le_mul (hMulBound_30 i) hN1 (Nat.cast_nonneg _) hValueNonneg_22
    nlinarith
  have hdiff := depMembership_11 (submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u) (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))) α β 0 (fun _ : Fin d => ((N : ℝ) + 1) * (kappa16 N q d t : ℝ)) Finset.univ
    (fun _ _ => mul_nonneg (by linarith) hValueNonneg_22)
    (fun i _ => xMemDep _ (grpOverGtSubfield hN σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i (pairInProof_27 i).1 (pairInProof_27 i).2 (h i) (hhom i))
      (by nlinarith [hMulBound_30 i]))
    (fun i _ => hMvPolynomialIdentity_22 i) (fun i _ => hSqrtBound_3 i)
  have hProdMemSubmoduleDep : ∏ i, colIdentityMemValuationSubring i ∈ submoduleDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1 (∑ _i : Fin d, ((kappa12 N q d t : ℝ) + kappa16 N q d t)) :=
    prodMemDep _ _ _ fun i _ => qMemDep_2 (mulMemDep (grpOverMemSubmoduleDep_5 (kappa10 N q t) _ _)
      (grpOverMemSubmoduleDep_5 (kappa10 N q t) _ _)) (by
        have : ((kappa16 N q d t - δ i : ℕ) : ℝ) ≤ kappa16 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
        linarith)
  have eSImpl : ∀ x : ℝ, ∑ _i : Fin d, x = d * x := fun x => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [eSImpl] at hProdMemSubmoduleDep
  rw [eSImpl] at hdiff
  have e2 : (∏ i, colIdentityMemValuationSubring i) * ∏ i, α i = (∏ i, colIdentityMemValuationSubring i) * (∏ i, α i - ∏ i, β i) +
      (∏ i, (C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) ^ δ i * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) ^ (kappa16 N q d t - δ i))) *
        ∏ i, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.maxLeRange, i)) ^ kappa12 N q d t *
          grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (aeval ![mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁, mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂] (h i)) := by
    have : (∏ i, colIdentityMemValuationSubring i) * ∏ i, β i = (∏ i, (C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) ^ δ i * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) ^ (kappa16 N q d t - δ i))) *
        ∏ i, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.maxLeRange, i)) ^ kappa12 N q d t * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (aeval ![mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁, mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂] (h i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [hP1, hβ]; ring
    rw [mul_sub, this]; ring
  rw [e2]
  refine add_mem ?_ ?_
  · exact xMemMul le_sup_right (depBound (le_max_of_le_right (le_of_eq (by ring))))
      (mulMemDep_7 _ hProdMemSubmoduleDep hdiff)
  · have hQ : ∏ i, (C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) ^ δ i * grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.g, i)) ^ (kappa16 N q d t - δ i)) ∈
        submoduleDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1 (∑ _i : Fin d, (kappa16 N q d t : ℝ)) :=
      prodMemDep _ _ _ fun i _ => qMemDep_2 (mulMemDep (powMemDep (depMembership_5 le_rfl (M₀ : (ResidueGeometry.PrimeFieldClosure p))) (δ i))
        (grpOverMemSubmoduleDep_5 (kappa10 N q t) _ _)) (by
          have : ((kappa16 N q d t - δ i : ℕ) : ℝ) ≤ kappa16 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
          simp only [mul_zero, zero_add]; linarith)
    rw [eSImpl] at hQ
    exact xMemDep _ (mulMemDep_7 _ hQ hkeyImpl) (le_max_left _ _)

theorem hcomapEqHh : ArithmeticRothCondition_21 := by
  intro naturalInProof_51 wittVector_119 hcomapEq hprimInProof_4 integerInProof_17 modelCondition_11 hDiv
  intro N q d t u hN hd p _ hp R _ σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ hjj hj hM hOneBound_23 hdetImpl c h' hc hh'
  classical
  obtain ⟨n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, hOnePointDistinct_2, finrankEqProd, hNormAddLe⟩ := arithmeticRothBound (N := N) (q := q) (d := d) (t := t) (u := u) hN hd
  have hT0Impl : (0 : ℝ) ≤ kappa12 N q d t := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ kappa10 N q t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ kappa5 N t := Nat.cast_nonneg _
  have hr1 : 1 ≤ kappa5 N t := Nat.one_le_iff_ne_zero.2 (by unfold kappa5 kappa4; positivity)
  have hAddEqUnfold : (4 * kappa10 N q t + 1) * (kappa10 N q t + 1) * (kappa5 N t + 1) ≤ kappa12 N q d t := by unfold kappa12; omega
  have hTm : ((4 * kappa10 N q t + 1) * (kappa10 N q t + 1) * (kappa5 N t + 1) : ℝ) ≤ kappa12 N q d t := by exact_mod_cast hAddEqUnfold
  have hcoordEach_2 : (4 * kappa10 N q t + 1 : ℝ) ≤ kappa12 N q d t := by
    have h1 : 4 * kappa10 N q t + 1 ≤ (4 * kappa10 N q t + 1) * ((kappa10 N q t + 1) * (kappa5 N t + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [← mul_assoc] at h1
    exact_mod_cast h1.trans hAddEqUnfold
  have hMulLeT : (kappa10 N q t + 1) * (kappa10 N q t + 2) ≤ kappa12 N q d t := by
    have h1 : kappa10 N q t + 2 ≤ (4 * kappa10 N q t + 1) * (kappa5 N t + 1) := by
      nlinarith only [hr1, Nat.zero_le (kappa10 N q t), Nat.zero_le (kappa10 N q t * kappa5 N t)]
    have h2 : (kappa10 N q t + 1) * (kappa10 N q t + 2) ≤ (4 * kappa10 N q t + 1) * (kappa10 N q t + 1) * (kappa5 N t + 1) :=
      calc _ ≤ (kappa10 N q t + 1) * ((4 * kappa10 N q t + 1) * (kappa5 N t + 1)) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    exact h2.trans hAddEqUnfold
  have hb : 8 * (q + 1) * N ≤ 2 ^ kappa6 N q := (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hc' : 8 * (q + 1) * N * 2 ^ N * 2 ^ ((kappa6 N q + 1) * N) ≤ 2 ^ kappa7 N q := by
    have e : 2 ^ kappa7 N q = 2 ^ kappa6 N q * 2 ^ N * 2 ^ ((kappa6 N q + 1) * N) := by
      rw [kappa7, pow_add, pow_add]; ring
    rw [e]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)
  choose P0 γ hEvalNeMapZero hMvPolynomialOptionEquivPolynomialAdjoin depInProof_161 depInProof_158 depInProof_163 using fun i : Fin d =>
    naturalInProof_51 p (ResidueGeometry.PrimeFieldClosure p) N q (kappa5 N t) (kappa6 N q) (kappa7 N q) (kappa9 N q t) (kappa10 N q t) (kappa12 N q d t)
      (matrixWittVector p N q d σ B i) (by omega) (lt_of_le_of_lt finrankEqProd hp) hb hc' rfl hMulLeT
  have hds : ∀ i, γ i ≤ kappa14 N q d t := by
    intro i
    have e : ((kappa14 N q d t : ℕ) : ℝ) = N * (kappa9 N q t + 3 + (kappa6 N q + 1 + 2 * kappa7 N q)) * kappa12 N q d t := by
      simp only [kappa14, kappa8]; push_cast; ring
    have := depInProof_161 i
    rw [e]; linarith
  have hByIdentity_12 : ∀ I : ProjectiveVarietiesCondition fun _ : Fin N => kappa10 N q t + 1, 0 ≤ asIdealEqP p 1 I :=
    fun I => degreeNonneg (fun _ => zero_le_one) I
  have hframe : ∀ i f (I : ProjectiveVarietiesCondition fun _ : Fin N => kappa10 N q t + 1), asIdealEqP p 1 I ≤ 4 * (kappa10 N q t : ℝ) → ∀ j,
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => kappa10 N q t + 1) (wittVectorAevalIdentity p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t) N (matrixWittVector p N q d σ B i f))
          (D p (ResidueGeometry.PrimeFieldClosure p) I (P0 i)) ∈ submoduleDep_3 p (fun _ : Fin N => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (valuationLtOne_2 {j}) (kappa9 N q t * kappa12 N q d t) := by
    intro i f I hI j
    exact qMemDep_4 (hcomapEq p (ResidueGeometry.PrimeFieldClosure p) N _ _ (P0 i) _ _ (detNeZero_30 σ B i f (hdetImpl i f)) (depInProof_158 i f) I hI j) (by linarith)
  have hchart : ∀ i f (I : ProjectiveVarietiesCondition fun _ : Fin N => kappa10 N q t + 1), asIdealEqP p 1 I ≤ 4 * (kappa10 N q t : ℝ) →
      ∀ (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ kappa5 N t) →
      ev (ResidueGeometry.PrimeFieldClosure p) _ (aevalIdentitySucc p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t) N e)
          (ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVectorAevalIdentity p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t) N (matrixWittVector p N q d σ B i f)) (D p (ResidueGeometry.PrimeFieldClosure p) I (P0 i))) ∈
        submoduleInProof_130 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t) N ((kappa9 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - kappa8 N q) * kappa12 N q d t +
          (kappa10 N q t + 1) * (kappa5 N t + 1)) := by
    intro i f I hI e he hle
    have hI' : asIdealEqP p 1 I ≤ ((4 * kappa10 N q t : ℕ) : ℝ) := by push_cast; exact hI
    have h1 := wittVector_119 p (ResidueGeometry.PrimeFieldClosure p) N (kappa5 N t) (kappa10 N q t) (4 * kappa10 N q t) (matrixWittVector p N q d σ B i f) e (P0 i) _
      (detNeZero_30 σ B i f (hdetImpl i f)) hle (depInProof_163 i f e he hle) I hI'
    refine qMemSubmodule_2 h1 ?_
    have hE : (1 : ℝ) ≤ ((∑ j, e j : ℕ) : ℝ) := by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 he
      rw [Pi.zero_apply] at hj
      have : e j ≤ ∑ j, e j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      exact_mod_cast (by omega : 1 ≤ ∑ j, e j)
    have hEquivIdentity : (kappa8 N q : ℝ) = kappa6 N q + 2 * kappa7 N q + 4 := by simp [kappa8]
    rw [show ((4 * kappa10 N q t : ℕ) : ℝ) = 4 * (kappa10 N q t : ℝ) by push_cast; ring, hEquivIdentity]
    nlinarith [mul_le_mul_of_nonneg_right hE hT0Impl, hTm]
  have hElimIdentity_3 : ∀ i (I : ProjectiveVarietiesCondition fun _ : Fin N => kappa10 N q t + 1) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)),
      asIdealEqP p 1 I ≤ 4 * (kappa10 N q t : ℝ) →
      (∃ R' : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1, R' ∈ submoduleDep p _ _ 1 (arithmeticRoth_15 N q d t) ∧
        R' ∈ submoduleDep p _ _ (fun x => inlInr_10 N q d t c h' x.1) (arithmeticRoth_5 N q d t u h' 0 / d) ∧
        subfieldInProof_24 p N q d t (kappa10 N q t + 1) i a (D p (ResidueGeometry.PrimeFieldClosure p) I (P0 i)) - R' ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) * submoduleDep p _ _ 1 (arithmeticRoth_15 N q d t)) ∧
      subfieldInProof_24 p N q d t (kappa10 N q t + 1) i a (D p (ResidueGeometry.PrimeFieldClosure p) I (P0 i)) ∈
        (Submodule.span (ResidueGeometry.PrimeFieldClosure p) {grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.existsMatrixTrace, i)) ^ kappa12 N q d t} ⊔ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))) * submoduleDep p _ _ 1 (arithmeticRoth_15 N q d t) ∧
      subfieldInProof_24 p N q d t (kappa10 N q t + 1) i a (D p (ResidueGeometry.PrimeFieldClosure p) I (P0 i)) ∈
        submoduleDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1 (kappa12 N q d t + (kappa14 N q d t : ℝ)) := by
    intro i I a hI
    have hEqImpl := depMembership_10 I (hMvPolynomialOptionEquivPolynomialAdjoin i)
    have hγ' : γ i - asIdealEqP p 1 I ≤ kappa14 N q d t := by linarith [hds i, hByIdentity_12 I]
    exact ⟨modelCondition_11 N q d t u hN hd p hp R σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ hdetImpl c h' hc hh' i a _ _ hEqImpl hγ'
        (fun f j => hframe i f I hI j),
      hDiv wittVector_119 N q d t u hN hd p hp R σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ hM hdetImpl i a _ _ hEqImpl hγ'
        (fun f e he hle => hchart i f I hI e he hle),
      qMemDep_2 (subfieldMemSubmoduleDep_5 i a hEqImpl) (by linarith [hByIdentity_12 I])⟩
  choose R' hR1 hR2Impl hR3 using fun i I a hI => (hElimIdentity_3 i I a hI).1
  have hk1' : (d : ℝ) * arithmeticRoth_15 N q d t ≤ kappa22 N q d t u := by exact_mod_cast n1
  have hMapMulIdentity_2 : (d : ℝ) * (kappa12 N q d t + arithmeticRoth_15 N q d t) ≤ kappa22 N q d t u := by exact_mod_cast n2Impl
  have hstepImpl : ∀ ch : Fin d → (ProjectiveVarietiesCondition (fun _ : Fin N => kappa10 N q t + 1) × (Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p))),
      (∀ i, asIdealEqP p 1 (ch i).1 ≤ 4 * (kappa10 N q t : ℝ)) →
      ∏ i, subfieldInProof_24 p N q d t (kappa10 N q t + 1) i (ch i).2 (D p (ResidueGeometry.PrimeFieldClosure p) (ch i).1 (P0 i)) ∈
        (submoduleSubfield_14 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u) (mvPolynomialInProof_40 N q d t R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂)
          (inlInr_10 N q d t c h') (arithmeticRoth_5 N q d t u h') (arithmeticRoth_6 N q d t u) 1 ⊔ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1))) * submoduleDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1 (d * (kappa12 N q d t + (kappa14 N q d t : ℝ) + arithmeticRoth_15 N q d t)) := by
    intro ch hch
    exact prodMemSubmoduleSubfield hd σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ c h' (Nat.cast_nonneg _) hk1' hMapMulIdentity_2 _
      (fun i => R' i (ch i).1 (ch i).2 (hch i)) (fun i => hR1 _ _ _ _) (fun i => hR2Impl _ _ _ _)
      (fun i => hR3 _ _ _ _) (fun i => (hElimIdentity_3 i _ _ (hch i)).2.1) (fun i => (hElimIdentity_3 i _ _ (hch i)).2.2)
  have hinj : ∀ i : Fin d,
      Function.Injective (fun x : Fin (N - 1) × Fin N => ((InrCarrierCarrier.y x.1 x.2 : InrCarrierCarrier N q d (kappa5 N t)), i)) := by
    intro i x y hxy
    have h1 := congrArg Prod.fst hxy
    simp only [InrCarrierCarrier.y, Sum.inl.injEq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 h1.2
  obtain ⟨h, hG, hkeyImpl⟩ := mvPolynomialMemSubmoduleDep (p := p) (dep := (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) (K := (ResidueGeometry.PrimeFieldClosure p)) (submoduleSubfield_14 p N q d (kappa5 N t) σ (kappa10 N q t + 1) (kappa22 N q d t u) (mvPolynomialInProof_40 N q d t R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂)
          (inlInr_10 N q d t c h') (arithmeticRoth_5 N q d t u h') (arithmeticRoth_6 N q d t u) 1 ⊔ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldInProof_9 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)))
    (fun ch : ProjectiveVarietiesCondition (fun _ : Fin N => kappa10 N q t + 1) × (Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p)) =>
      asIdealEqP p 1 ch.1 ≤ 4 * (kappa10 N q t : ℝ))
    (fun i => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrierCarrier.maxLeRange, i)) ^ kappa12 N q d t)
    (fun i ch => ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => kappa10 N q t + 1) (subfieldInProof_14 p N q d t (kappa10 N q t + 1) i ch.2)
      (D p (ResidueGeometry.PrimeFieldClosure p) ch.1 (P0 i)))
    (fun _ => {h | h ≠ 0 ∧ ∃ δ, h.IsHomogeneous δ ∧ δ ≤ kappa16 N q d t})
    (fun i h => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (aeval ![mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₁, mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrierCarrier.y b j' : InrCarrierCarrier N q d (kappa5 N t)), i)) j₂] h))
    (δ₀ := d * (kappa12 N q d t + (kappa14 N q d t : ℝ) + arithmeticRoth_15 N q d t)) (b := arithmeticRoth_69 N (kappa10 N q t) (kappa14 N q d t))
    (fun ch hch => hstepImpl ch hch) ⟨(0, 0), by simp [asIdealEqP]⟩
    (fun i nonUnitalSubalgebra hNN => by
      obtain ⟨hb, hSubfield_6, complexInProof_10, tendstoInProof_16, hMulEqLeMulOfOneLeLeft_4, hbmImpl⟩ := hprimInProof_4 p (ResidueGeometry.PrimeFieldClosure p) (InrCarrierCarrier N q d (kappa5 N t) × Fin d) N (kappa10 N q t)
        (kappa14 N q d t) (fun b j => ((InrCarrierCarrier.y b j : InrCarrierCarrier N q d (kappa5 N t)), i)) hN (hinj i)
        (lt_of_le_of_lt hOnePointDistinct_2 hp) (P0 i) (γ i) (hEvalNeMapZero i) (hMvPolynomialOptionEquivPolynomialAdjoin i) (hds i) nonUnitalSubalgebra
        (fun a I hI => hNN (I, a) hI) j₁ j₂ hj
      exact ⟨hb, ⟨complexInProof_10, hSubfield_6, tendstoInProof_16, hMulEqLeMulOfOneLeLeft_4⟩, hbmImpl⟩)
  choose δ hMinLeRightIdentity hPowEqLeSelfPow_2 using fun i => (hG i).2
  refine ⟨fun i => mvPolynomialInProof_46 (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) (h i), δ,
    fun i => ⟨mvPolynomialNeZero_8 _ (hG i).1, mvPolynomialIsHomogeneous_5 _ (hMinLeRightIdentity i), hPowEqLeSelfPow_2 i⟩, ?_⟩
  have key := subfieldMemSubmoduleSubfield hN σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ c h' integerInProof_17 hNormAddLe h δ hMinLeRightIdentity hPowEqLeSelfPow_2 hkeyImpl
  refine xMemDep _ key ?_
  have hn3 : ((d * (kappa12 N q d t + kappa14 N q d t + arithmeticRoth_15 N q d t) + d * arithmeticRoth_69 N (kappa10 N q t) (kappa14 N q d t) +
      d * kappa16 N q d t : ℕ) : ℝ) ≤ arithmeticRoth_22 N q d t u := by exact_mod_cast toNNRealSubmodule
  have hLeTransIdentity : ((d * ((N + 1) * kappa16 N q d t) + d * (kappa12 N q d t + kappa16 N q d t) : ℕ) : ℝ) ≤ arithmeticRoth_22 N q d t u := by
    exact_mod_cast powBoundInProof_3
  push_cast at hn3 hLeTransIdentity
  exact max_le (by linarith) (by linarith)

end Arithmetic.Roth.Subspace
