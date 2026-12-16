import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.MvPolynomial

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic BinaryAevalXLeftTheory

theorem arithmeticRothBound {N q d t u : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * explicitBounds_35 N q d t ≤ primeWittVector N q d t u ∧
    d * (explicitBounds_8 N q d t + explicitBounds_35 N q d t) ≤ primeWittVector N q d t u ∧
    d * (explicitBounds_8 N q d t + explicitBounds_27 N q d t + explicitBounds_35 N q d t) + d * explicitBounds_38 N (explicitBounds_10 N q t) (explicitBounds_27 N q d t) +
      d * explicitBounds_25 N q d t ≤ explicitBounds_46 N q d t u ∧
    d * ((N + 1) * explicitBounds_25 N q d t) + d * (explicitBounds_8 N q d t + explicitBounds_25 N q d t) ≤ explicitBounds_46 N q d t u ∧
    explicitBounds_25 N q d t ≤ primeWittVector N q d t u ∧ matrixZModEqProd N q t ≤ primeWittVector N q d t u ∧ 1 ≤ primeWittVector N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + explicitBounds_10 N q t + matrixZModEqProd N q t + kappa11 N q d t + explicitBounds_8 N q d t + eD
      N q d t + explicitBounds_21 N q t +
    explicitBounds_27 N q d t + explicitBounds_25 N q d t + explicitBounds_42 N q d t u + explicitBounds_30 N q d t u (d + 1) + explicitBounds_31 N q d t u (d + 1) +
    explicitBounds_29 N q d t + explicitBounds_22 N q t + 10 := ⟨_, rfl⟩
  have hk : primeWittVector N q d t u = S ^ 8 := by rw [hS]; rfl
  have hkkImpl : explicitBounds_46 N q d t u = S ^ 8 / 2 := by rw [← hk]; rfl
  have hPowEqLeTrans_10 : 10 ≤ S := by omega
  have hNS : N ≤ S := by omega
  have hdSImpl : d ≤ S := by omega
  have hTS : explicitBounds_8 N q d t ≤ S := by omega
  have hDS : explicitBounds_27 N q d t ≤ S := by omega
  have hIntermediateFieldEqTop_4 : explicitBounds_25 N q d t ≤ S := by omega
  have hmSImpl : explicitBounds_10 N q t ≤ S := by omega
  have hrS : matrixZModEqProd N q t ≤ S := by omega
  have hA1 : 1 ≤ kappa11 N q d t := by unfold kappa11; omega
  have hc2Impl : explicitBounds_8 N q d t * (eD N q d t + 1) ≤ explicitBounds_42 N q d t u := by
    unfold explicitBounds_42
    have h1 : explicitBounds_8 N q d t * (eD N q d t + 1) ≤
        2 * explicitBounds_8 N q d t * (2 * kappa11 N q d t * eD N q d t + 2 * kappa11 N q d t) + explicitBounds_8 N q d t +
          2 * explicitBounds_25 N q d t * N := by
      have h1a : eD N q d t ≤ 2 * kappa11 N q d t * eD N q d t + 2 * kappa11 N q d t := by
        have : eD N q d t ≤ kappa11 N q d t * eD N q d t := Nat.le_mul_of_pos_left _ hA1
        rw [mul_assoc]
        omega
      have h1b : explicitBounds_8 N q d t * (eD N q d t + 1) ≤
          explicitBounds_8 N q d t * (2 * kappa11 N q d t * eD N q d t + 2 * kappa11 N q d t) + explicitBounds_8 N q d t := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h1a) _
      have lamInProof_88 : explicitBounds_8 N q d t * (2 * kappa11 N q d t * eD N q d t + 2 * kappa11 N q d t) ≤
          2 * explicitBounds_8 N q d t * (2 * kappa11 N q d t * eD N q d t + 2 * kappa11 N q d t) := by
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      omega
    have h2 : 1 ≤ d * N * (u + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_left _ h2
  have hbase : explicitBounds_8 N q d t * (eD N q d t + 1) + explicitBounds_27 N q d t + explicitBounds_21 N q t + explicitBounds_22 N q t + 4 ≤
      S := by omega
  have hValuedStrictBound : explicitBounds_35 N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have hbdImpl : explicitBounds_38 N (explicitBounds_10 N q t) (explicitBounds_27 N q d t) ≤ 4 * S * (S + 1) * (S + S + 1) := by
    have e : explicitBounds_39 (explicitBounds_10 N q t) (explicitBounds_27 N q d t) = explicitBounds_25 N q d t := rfl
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
    calc d * explicitBounds_35 N q d t ≤ S * S ^ 4 := Nat.mul_le_mul hdSImpl hValuedStrictBound
      _ = S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [hPowEqPowSucc_8, hPowEqPowSucc_9, hPowEqPowSucc_3, hPowEqBy_108, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]
    calc d * (explicitBounds_8 N q d t + explicitBounds_35 N q d t) ≤ S * (S + S ^ 4) := Nat.mul_le_mul hdSImpl (by omega)
      _ = S ^ 2 + S ^ 5 := by ring
      _ ≤ S ^ 8 := by linarith only [hPowEqPowSucc_8, hPowEqPowSucc_9, hPowEqPowSucc_3, hPowEqBy_108, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hkkImpl, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * (explicitBounds_8 N q d t + explicitBounds_27 N q d t + explicitBounds_35 N q d t) ≤ S * (S + S + S ^ 4) :=
      Nat.mul_le_mul hdSImpl (by omega)
    have h2 : d * explicitBounds_38 N (explicitBounds_10 N q t) (explicitBounds_27 N q d t) ≤ S * (4 * S * (S + 1) * (S + S + 1)) :=
      Nat.mul_le_mul hdSImpl hbdImpl
    have h3 : d * explicitBounds_25 N q d t ≤ S * S := Nat.mul_le_mul hdSImpl hIntermediateFieldEqTop_4
    have e : (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 =
        2 * S ^ 5 + 16 * S ^ 4 + 24 * S ^ 3 + 14 * S ^ 2 := by ring
    calc _ ≤ (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 :=
          Nat.mul_le_mul_right 2 (add_le_add (add_le_add h1 h2) h3)
      _ = _ := e
      _ ≤ S ^ 8 := by linarith only [hPowEqPowSucc_8, hPowEqPowSucc_9, hPowEqPowSucc_3, hPowEqBy_108, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
            Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hkkImpl, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * ((N + 1) * explicitBounds_25 N q d t) ≤ S * ((S + 1) * S) :=
      Nat.mul_le_mul hdSImpl (Nat.mul_le_mul (by omega) hIntermediateFieldEqTop_4)
    have h2 : d * (explicitBounds_8 N q d t + explicitBounds_25 N q d t) ≤ S * (S + S) := Nat.mul_le_mul hdSImpl (by omega)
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

theorem grpOverIdentity_5 {K : Type} [Field K] {κ : Type} (dep : κ → ℕ) (c : K) : grpOver p dep K (C c) =
    C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

theorem renameGtMvPolynomial_2 {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : InrCarrier N q d => (l, i)) (mvPolynomialInProof_141 (N := N) (q := q) (d := d) R j)) =
      mvPolynomialInProof_38 K (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j := by
  rw [mvPolynomialInProof_141, mvPolynomialInProof_38, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one,
      AlgHom.map_det,
    RingHom.map_det]
  congr 2
  ext b i'
  simp

theorem grpOverMemSubmodule_4 (hbrImpl : PrimeWittVectorCondition_24) (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (hk : 1 ≤ primeWittVector N q d t u) :
    grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
            (C (M₀ : ResidueGeometry.PrimeFieldClosure p) * mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p)
                (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁ -
            X (InrCarrier.g, i) * X (InrCarrier.a, i)) ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
              (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1)) ∧
    grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
            (C (M₀ : ResidueGeometry.PrimeFieldClosure p) * (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p)
                (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₂ +
            C (jjImpl : ResidueGeometry.PrimeFieldClosure p) * mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p)
                (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁) - X (InrCarrier.g, i) * X
                    (InrCarrier.comapIdentity, i)) ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
              (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1)) := by
  have key := fun x => hbrImpl N q d t u p R σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ x i hk
  constructor
  · convert key (.inr (.inr (.inr (.inr 1)))) using 2
    simp [mvPolynomialInProof_102, mvPolynomialInProof_155, renameGtMvPolynomial_2]
  · convert key (.inr (.inr (.inr (.inr 2)))) using 2
    simp [mvPolynomialInProof_102, mvPolynomialInProof_155, renameGtMvPolynomial_2]

end depInProof_153

section depInProof_155
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem grpOverGtSubfield (hN : 2 ≤ N) (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (hr1 : grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
        (C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p)
            (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁ - X (InrCarrier.g, i) * X (InrCarrier.a, i)) ∈ submoduleInProof_15 p
                (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
          (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1)))
    (hr2Impl : grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
        (C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p)
            (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₂ + C (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) * mvPolynomialInProof_38
                (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁) -
        X (InrCarrier.g, i) * X (InrCarrier.comapIdentity, i)) ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
          (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1)))
    (h : MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.g, i)) ^ δ *
            aeval ![grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.a, i)),
                grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.comapIdentity, i))]
                        (mvPolynomialInProof_46 (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) h) -
      C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) ^ δ * grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
          (ResidueGeometry.PrimeFieldClosure p) (aeval ![mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p)
              (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁,
                  mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₂] h) ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
          (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1)) * submoduleDep p
          (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1 (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, grpOverIdentity_5] at hr1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, grpOverIdentity_5, grpOverIdentity_5] at hr2Impl
  have evalIdentity : grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
      (aeval ![mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁,
          mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₂] h) =
      aeval ![grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
          (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁),
              grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                      (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
        ((![mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁,
            mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₂] : Fin 2 →
                    MvPolynomial _ (ResidueGeometry.PrimeFieldClosure p)) j)) =
        ![grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
            (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁),
                grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                        (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₂)] := by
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
  have hX1 : ∀ l, grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X l) ∈ submoduleDep p
      (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1 1 :=
          fun l => depMembership_4 (p := p) (K := (ResidueGeometry.PrimeFieldClosure p)) (explicitBounds_10 N q t) l
  refine xMemDep _ (aevalMemDep_2 (b := 0) (c := (N : ℝ) + 1) _ _ _
      (by positivity) ?_ ?_ ?_ h
    hh.totalDegree_le) (by simp)
  · intro j
    fin_cases j
    · refine xMemDep_2 _ le_rfl ?_
      show grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.g, i)) * grpOver p
          (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.a, i)) -
        C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
            (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p)
                (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁) ∈ _
      have e : grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
          (X (InrCarrier.g, i)) * grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
              (X (InrCarrier.a, i)) -
          C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
              (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p)
                  (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁) =
          -(C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
              (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p)
                  (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁) - grpOver p
                  (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                      (X (InrCarrier.g, i)) * grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
                          (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.a, i))) := by
        ring
      rw [e]
      exact neg_mem hr1
    · refine xMemDep_2 _ le_rfl ?_
      show grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
          (X (InrCarrier.g, i)) * (grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
              (X (InrCarrier.comapIdentity, i)) -
          algebraMap (ResidueGeometry.PrimeFieldClosure p) _ (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p
              (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.a, i))) -
        C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
            (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p)
                (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₂) ∈ _
      have e : grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
          (X (InrCarrier.g, i)) * (grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
              (X (InrCarrier.comapIdentity, i)) -
          algebraMap (ResidueGeometry.PrimeFieldClosure p) _ (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p
              (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.a, i))) -
          C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
              (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p)
                  (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₂) =
          -(C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * (grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
              (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p)
                  (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₂) + C
                  (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
                           (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p)
                               (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁)) -
            grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                    (X (InrCarrier.g, i)) * grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                        (X (InrCarrier.comapIdentity, i))) +
          (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) • (C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p
                   (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                       (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁) -
            grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                    (X (InrCarrier.g, i)) * grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                        (X (InrCarrier.a, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem hr2Impl) (Submodule.smul_mem _ _ hr1)
  · intro j
    fin_cases j
    · show grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.g, i)) * grpOver p
          (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.a, i)) ∈ _
      exact qMemDep_2 (mulMemDep (hX1 _) (hX1 _)) (by linarith)
    · show grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
          (X (InrCarrier.g, i)) * (grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
              (X (InrCarrier.comapIdentity, i)) -
          algebraMap (ResidueGeometry.PrimeFieldClosure p) _ (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p
              (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.a, i))) ∈ _
      rw [← Algebra.smul_def]
      exact qMemDep_2 (mulMemDep (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _))))
          (by linarith)
  · intro j
    fin_cases j
    · show C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
          (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁) ∈ _
      exact qMemDep_2 (mulMemDep (depMembership_5 le_rfl _) (grpOverMemSubmoduleDep_4 (explicitBounds_10 N q t) N _ j₁))
          (by linarith)
    · show C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) * grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
          (ResidueGeometry.PrimeFieldClosure p) (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₂) ∈ _
      exact qMemDep_2 (mulMemDep (depMembership_5 le_rfl _) (grpOverMemSubmoduleDep_4 (explicitBounds_10 N q t) N _ j₂))
          (by linarith)

end depInProof_155

theorem qMemDep_4 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
    {ω : ι → ℝ}
    {x y : ℝ} {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep_3 p dep K ω x) (h : y ≤ x) : Q ∈ submoduleDep_3 p dep K ω y :=
  depIffSupport_3.2 fun a ha => h.trans (depIffSupport_3.1 hQ a ha)

theorem detNeZero_27 {p : ℕ} [Fact p.Prime] {N q d : ℕ} {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (i : Fin d)
    (f : Fin q) (h : (σ i (B f).det).coeff 0 ≠ 0) : (matrixWittVector_2 p N q d σ B i f).det.coeff 0 ≠ 0 := by
  have hu : IsUnit (σ i (B f).det) := WittVector.isUnit_of_coeff_zero_ne_zero _ h
  have e1 : ((B f).map (σ i)).det = σ i (B f).det := (RingHom.map_det (σ i) (B f)).symm
  rw [matrixWittVector_2, Matrix.det_nonsing_inv, e1, ← hu.unit_spec, Ring.inverse_unit]
  intro h0
  have e2 := congrArg (fun w : WittVector p (ResidueGeometry.PrimeFieldClosure p) => w.coeff 0) (Units.mul_inv hu.unit)
  simp only [WittVector.mul_coeff_zero, h0, mul_zero, WittVector.one_coeff_zero] at e2
  exact zero_ne_one e2

theorem grpOverEqAeval_2 {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ) {K : Type} [Field K]
    (f : Fin 2 → MvPolynomial ι K) (h : MvPolynomial (Fin 2) K) :
    grpOver p dep K (aeval f h) = aeval (fun j => grpOver p dep K (f j)) h := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem subfieldMemSubmoduleSubfield {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]
    (hN : 2 ≤ N)
    (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (finiteIndexInProof_15 : Fin d → Fin q)
    (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) (integerInProof_17 : PrimeWittVectorCondition_24)
    (hk1Impl : 1 ≤ primeWittVector N q d t u) (h : Fin d → MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)) (δ : Fin d → ℕ)
    (hhom : ∀ i, (h i).IsHomogeneous (δ i)) (hle : ∀ i, δ i ≤ explicitBounds_25 N q d t) {δ₁ : ℝ}
    (hkeyImpl : ∏ i, grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
        (X (InrCarrier.maxLeRange, i)) ^ explicitBounds_8 N q d t * grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
            (ResidueGeometry.PrimeFieldClosure p) (aeval ![mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p)
                (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁,
                    mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₂] (h i)) ∈
      (submoduleSubfield_21 p N q d σ (explicitBounds_10 N q t + 1) (primeWittVector N q d t u) (mvPolynomialInProof_102 N q d t R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂)
          (inlInr_25 N q d t c h') (explicitBounds_19 N q d t u h') (explicitBounds_18 N q d t u) 1 ⊔ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p)
              (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
          (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1))) * submoduleDep p
          (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1 δ₁) :
    subfieldInProof_31 p N q d t * subfieldInProof_99 p N q d t (fun i => mvPolynomialInProof_46 (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) (h i)) ∈
      (submoduleSubfield_21 p N q d σ (explicitBounds_10 N q t + 1) (primeWittVector N q d t u) (mvPolynomialInProof_102 N q d t R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂)
          (inlInr_25 N q d t c h') (explicitBounds_19 N q d t u h') (explicitBounds_18 N q d t u) 1 ⊔ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p)
              (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
          (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1))) * submoduleDep p
          (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1
        (max (δ₁ + d * explicitBounds_25 N q d t) (0 + d * ((N + 1) * explicitBounds_25 N q d t) +
            d * (explicitBounds_8 N q d t + explicitBounds_25 N q d t))) := by
  classical
  have pairInProof_27 := fun i => grpOverMemSubmodule_4 integerInProof_17 σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i hk1Impl
  have hX1 : ∀ l, grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X l) ∈ submoduleDep p
      (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1 1 :=
          fun l => depMembership_4 (p := p) (K := (ResidueGeometry.PrimeFieldClosure p)) (explicitBounds_10 N q t) l
  have hValueNonneg_22 : (0 : ℝ) ≤ explicitBounds_25 N q d t := Nat.cast_nonneg _
  have hT0Impl : (0 : ℝ) ≤ explicitBounds_8 N q d t := Nat.cast_nonneg _
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hMulBound_30 : ∀ i, (δ i : ℝ) ≤ explicitBounds_25 N q d t := fun i => by exact_mod_cast hle i
  have mvPolynomialInProof_12 : subfieldInProof_31 p N q d t = ∏ i, grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
      (X (InrCarrier.maxLeRange, i)) ^ explicitBounds_8 N q d t * grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
          (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.g, i)) ^ explicitBounds_25 N q d t := by
    simp only [subfieldInProof_31, map_prod, map_mul, map_pow]
  have ePImpl : subfieldInProof_99 p N q d t (fun i => mvPolynomialInProof_46 (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) (h i)) =
      ∏ i, aeval (fun j => grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
          ((![X (InrCarrier.a, i), X (InrCarrier.comapIdentity, i)] : Fin 2 → MvPolynomial _ (ResidueGeometry.PrimeFieldClosure p)) j))
        (mvPolynomialInProof_46 (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) (h i)) := by
    simp only [subfieldInProof_99, map_prod, grpOverEqAeval_2]
  have eA : ∀ i, (fun j => grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
      ((![X (InrCarrier.a, i), X (InrCarrier.comapIdentity, i)] : Fin 2 → MvPolynomial _ (ResidueGeometry.PrimeFieldClosure p)) j)) =
      ![grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.a, i)),
          grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.comapIdentity, i))] := by
    intro i; funext j; fin_cases j <;> rfl
  simp only [eA] at ePImpl
  rw [mvPolynomialInProof_12, ePImpl, ← Finset.prod_mul_distrib]
  have eT : ∀ i, grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
      (X (InrCarrier.maxLeRange, i)) ^ explicitBounds_8 N q d t * grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
          (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.g, i)) ^ explicitBounds_25 N q d t *
      aeval ![grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.a, i)),
          grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.comapIdentity, i))]
                  (mvPolynomialInProof_46 (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) (h i)) =
      (grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
          (X (InrCarrier.maxLeRange, i)) ^ explicitBounds_8 N q d t * grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
              (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.g, i)) ^ (explicitBounds_25 N q d t - δ i)) *
      (grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.g, i)) ^ δ i *
        aeval ![grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.a, i)),
            grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.comapIdentity, i))]
                    (mvPolynomialInProof_46 (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) (h i))) := by
    intro i
    have e : grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
        (X (InrCarrier.g, i)) ^ explicitBounds_25 N q d t =
        grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                (X (InrCarrier.g, i)) ^ (explicitBounds_25 N q d t - δ i) * grpOver p
                (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.g, i)) ^ δ i := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [e]; ring
  rw [Finset.prod_congr rfl fun i _ => eT i, Finset.prod_mul_distrib]
  set α : Fin d → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1 :=
      fun i => grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
          (X (InrCarrier.g, i)) ^ δ i *
    aeval ![grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.a, i)),
        grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.comapIdentity, i))]
                (mvPolynomialInProof_46 (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) (h i)) with hα
  set β : Fin d → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1 :=
      fun i => C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) ^ δ i *
    grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
            (aeval ![mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁,
                mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₂] (h i)) with hβ
  set colIdentityMemValuationSubring : Fin d → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1 :=
      fun i => grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
          (X (InrCarrier.maxLeRange, i)) ^ explicitBounds_8 N q d t *
    grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
            (X (InrCarrier.g, i)) ^ (explicitBounds_25 N q d t - δ i) with hP1
  have hMvPolynomialIdentity_22 : ∀ i, α i ∈ submoduleDep p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1
      (((N : ℝ) + 1) * explicitBounds_25 N q d t) := by
    intro i
    have h1 := aevalMemDep (p := p) (ω := 1)
        ![grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.a, i)),
            grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.comapIdentity, i))]
      zero_le_one (fun j => by fin_cases j <;> exact hX1 _)
          (mvPolynomialInProof_46 (jjImpl : (ResidueGeometry.PrimeFieldClosure p)) (h i))
      (mvPolynomialIsHomogeneous_5 _ (hhom i)).totalDegree_le
    refine qMemDep_2 (mulMemDep (grpOverMemSubmoduleDep_5 (explicitBounds_10 N q t) _ (δ i)) h1) ?_
    nlinarith [hMulBound_30 i, Nat.cast_nonneg (α := ℝ) (δ i)]
  have hSqrtBound_3 : ∀ i, β i ∈ submoduleDep p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1
      (((N : ℝ) + 1) * explicitBounds_25 N q d t) := by
    intro i
    have h1 := aevalMemDep (p := p) (ω := 1)
        (fun j => grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
            ((![mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁,
                mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₂] :
      Fin 2 → MvPolynomial _ (ResidueGeometry.PrimeFieldClosure p)) j)) (Nat.cast_nonneg (N - 1)) (fun j => by
        fin_cases j
        · show grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
              (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁) ∈ _
          exact grpOverMemSubmoduleDep_4 (p := p) (K := (ResidueGeometry.PrimeFieldClosure p)) (explicitBounds_10 N q t) N _ j₁
        · show grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
              (mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₂) ∈ _
          exact grpOverMemSubmoduleDep_4 (p := p) (K := (ResidueGeometry.PrimeFieldClosure p)) (explicitBounds_10 N q t) N _ j₂) (h i)
              (hhom i).totalDegree_le
    rw [← grpOverEqAeval_2] at h1
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
      linarith
    refine qMemDep_2 (mulMemDep (powMemDep (depMembership_5 le_rfl (M₀ : (ResidueGeometry.PrimeFieldClosure p))) (δ i)) h1) ?_
    have : (δ i : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ explicitBounds_25 N q d t * ((N : ℝ) + 1) :=
      mul_le_mul (hMulBound_30 i) hN1 (Nat.cast_nonneg _) hValueNonneg_22
    nlinarith
  have hdiff := depMembership_11 (submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
      (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1))) α β 0
      (fun _ : Fin d => ((N : ℝ) + 1) * (explicitBounds_25 N q d t : ℝ)) Finset.univ
    (fun _ _ => mul_nonneg (by linarith) hValueNonneg_22)
    (fun i _ => xMemDep _ (grpOverGtSubfield hN σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ i (pairInProof_27 i).1 (pairInProof_27 i).2
        (h i) (hhom i))
      (by nlinarith [hMulBound_30 i]))
    (fun i _ => hMvPolynomialIdentity_22 i) (fun i _ => hSqrtBound_3 i)
  have hProdMemSubmoduleDep : ∏ i, colIdentityMemValuationSubring i ∈ submoduleDep p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1
      (∑ _i : Fin d, ((explicitBounds_8 N q d t : ℝ) + explicitBounds_25 N q d t)) :=
    prodMemDep _ _ _ fun i _ => qMemDep_2 (mulMemDep (grpOverMemSubmoduleDep_5 (explicitBounds_10 N q t) _ _)
      (grpOverMemSubmoduleDep_5 (explicitBounds_10 N q t) _ _)) (by
        have : ((explicitBounds_25 N q d t - δ i : ℕ) : ℝ) ≤ explicitBounds_25 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
        linarith)
  have eSImpl : ∀ x : ℝ, ∑ _i : Fin d, x = d * x := fun x => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [eSImpl] at hProdMemSubmoduleDep
  rw [eSImpl] at hdiff
  have e2 : (∏ i, colIdentityMemValuationSubring i) * ∏ i, α i = (∏ i, colIdentityMemValuationSubring i) * (∏ i, α i - ∏ i, β i) +
      (∏ i, (C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) ^ δ i * grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
          (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.g, i)) ^ (explicitBounds_25 N q d t - δ i))) *
        ∏ i, grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
            (X (InrCarrier.maxLeRange, i)) ^ explicitBounds_8 N q d t *
          grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
                  (aeval ![mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁,
                      mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₂] (h i)) := by
    have : (∏ i, colIdentityMemValuationSubring i) * ∏ i, β i = (∏ i, (C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) ^ δ i * grpOver p
        (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
            (X (InrCarrier.g, i)) ^ (explicitBounds_25 N q d t - δ i))) *
        ∏ i, grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
            (X (InrCarrier.maxLeRange, i)) ^ explicitBounds_8 N q d t * grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
                (ResidueGeometry.PrimeFieldClosure p) (aeval ![mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p)
                    (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₁,
                        mvPolynomialInProof_38 (ResidueGeometry.PrimeFieldClosure p) (fun b j' => ((InrCarrier.y b j' : InrCarrier N q d), i)) j₂]
                                (h i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [hP1, hβ]; ring
    rw [mul_sub, this]; ring
  rw [e2]
  refine add_mem ?_ ?_
  · exact xMemMul le_sup_right (depBound (le_max_of_le_right (le_of_eq (by ring))))
      (mulMemDep_7 _ hProdMemSubmoduleDep hdiff)
  · have hQ : ∏ i, (C (M₀ : (ResidueGeometry.PrimeFieldClosure p)) ^ δ i * grpOver p
        (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
            (X (InrCarrier.g, i)) ^ (explicitBounds_25 N q d t - δ i)) ∈
        submoduleDep p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1
                (∑ _i : Fin d, (explicitBounds_25 N q d t : ℝ)) :=
      prodMemDep _ _ _ fun i _ => qMemDep_2
          (mulMemDep (powMemDep (depMembership_5 le_rfl (M₀ : (ResidueGeometry.PrimeFieldClosure p))) (δ i))
        (grpOverMemSubmoduleDep_5 (explicitBounds_10 N q t) _ _)) (by
          have : ((explicitBounds_25 N q d t - δ i : ℕ) : ℝ) ≤ explicitBounds_25 N q d t := Nat.cast_le.2 (Nat.sub_le _ _)
          simp only [mul_zero, zero_add]; linarith)
    rw [eSImpl] at hQ
    exact xMemDep _ (mulMemDep_7 _ hQ hkeyImpl) (le_max_left _ _)

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
