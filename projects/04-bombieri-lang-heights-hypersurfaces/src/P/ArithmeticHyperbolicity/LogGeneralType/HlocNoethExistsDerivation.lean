import P.ArithmeticHyperbolicity.LogGeneralType.BirationalData
import P.ArithmeticHyperbolicity.ModelsAndBlowups.Constants
import P.ArithmeticHyperbolicity.ModelsAndBlowups.PluriFormPiTensorProduct

noncomputable section

open Arithmetic.V.SchemeSetting Arithmetic.Hyperbolic.RankMatrixRankEqFinrankSpanColsTheory Arithmetic.Hyperbolic.TprodPiTensorProductTheory

namespace Arithmetic.Hyperbolic.Log

namespace TprodDetMulRowTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem linearIndependentInProof_2 {ξ : Fin n → K} {D : Fin n → Derivation k K K}
    (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0) : LinearIndependent K D := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (fun E : Derivation k K K => E (ξ i)) hg
  simpa [hD] using h

theorem detIdentity_77 {P : ℕ} (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K)
    (D D' : Fin n → Derivation k K K) (T : Matrix (Fin n) (Fin n) K)
    (hT : ∀ j z, D' j z = ∑ m, T j m * D m z) (α : Fin (n + 1) → Fin P) :
    adjugateEqPerm (consInProof_3 ω ε D') α = T.det * adjugateEqPerm (consInProof_3 ω ε D) α := by
  have hD' : ∀ j, D' j = ∑ m, T j m • D m := fun j => by
    ext z
    simp [hT]
  have hmat : (Matrix.of fun a b => consInProof_3 ω ε D' a (α b)) =
      matrixInProof_252 T * Matrix.of fun a b => consInProof_3 ω ε D a (α b) := by
    ext a b
    cases a using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, matrixInProof_252, consInProof_3]
    | succ j => simp [Matrix.mul_apply, Fin.sum_univ_succ, matrixInProof_252, consInProof_3, hD']
  rw [adjugateEqPerm, adjugateEqPerm, hmat, Matrix.det_mul, matrixEqDet_10]

variable [CharZero k]

theorem existsDerivation_15 (hlocNoeth : CharZeroHasTrdegCondition) (Y : Model k K) {P : ℕ}
    (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) (hK : HasTrdeg k K n)
    (hminImpl : ∀ D : Fin n → Derivation k K K, LinearIndependent K D →
      ∃ α, adjugateEqPerm (consInProof_3 ω ε D) α ≠ 0) :
    ∃ (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K),
      IsTranscendenceBasisConjIdentity Y.x ω ε ξ D l ζ := by
  classical
  obtain ⟨hOneIdentity_16, hValueNeZero_17⟩ := hK
  obtain ⟨D0Impl, hD0⟩ := exists_commuting_dual_derivations hValueNeZero_17
  obtain ⟨α0, hα0⟩ := hminImpl D0Impl (linearIndependentInProof_2 hD0)
  let z : Fin (Y.M + 1) × (Fin (n + 1) → Fin P) → K := fun p =>
    Y.x p.1 * adjugateEqPerm (consInProof_3 ω ε D0Impl) p.2
  have hz0Impl : z (0, α0) ≠ 0 := by simp [z, Y.x_zero, hα0]
  have hadj : IntermediateField.adjoin k (Set.range fun p => z p / z (0, α0)) = ⊤ := by
    rw [eq_top_iff, ← Y.adjoin_x]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨b, rfl⟩
    exact ⟨(b, α0), by simp [z, Y.x_zero, hα0]⟩
  obtain ⟨ζ, hspanImpl, hValueNonneg_2, hbasis, hdom⟩ := hlocNoeth k K _ n z (0, α0) ⟨hOneIdentity_16, hValueNeZero_17⟩ hz0Impl hadj
  obtain ⟨D, hD⟩ := exists_commuting_dual_derivations hbasis
  let T : Matrix (Fin n) (Fin n) K := Matrix.of fun j m => D0Impl j (ζ m.succ / ζ 0)
  have hT : ∀ j w, D0Impl j w = ∑ m, T j m * D m w := fun j w => algebraMapIdentity_63 hbasis hD (D0Impl j) w
  have hdetImpl : T.det ≠ 0 := by
    let S : Matrix (Fin n) (Fin n) K := Matrix.of fun m j => D m (hOneIdentity_16 j)
    have hTS : T * S = 1 := by
      ext j j'
      have h := hD0 j' j
      rw [hT] at h
      simp only [T, Matrix.of_apply] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [T, S, Matrix.of_apply]
      rw [h]
      by_cases hj : j = j'
      · simp [hj]
      · simp [hj, Ne.symm hj]
    exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hTS, Matrix.det_one])
  have hMatrixGt := detIdentity_77 ω ε D D0Impl T hT
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (hspanImpl i)
  have hvalImpl : ∀ i, (Fin.cons 1 (fun j => ζ j.succ / ζ 0) : Fin (n + 1) → K) i * (ζ 0 / T.det) =
      (T.det)⁻¹ * ζ i := by
    intro i
    cases i using Fin.cases with
    | zero => simp; ring
    | succ j => simp; field_simp
  refine ⟨fun j => ζ j.succ / ζ 0, D, fun i a α => c i (a, α), ζ 0 / T.det, hbasis, hD,
    div_ne_zero hValueNonneg_2 hdetImpl, ?_, ?_⟩
  · intro i
    rw [hvalImpl, ← hc i]
    simp only [conjIdentity, z, hMatrixGt, Fintype.sum_prod_type, Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
    field_simp
  · intro a α
    have h := (hdom (a, α)).pivotInProof (T.det)⁻¹
    simp only [z, hMatrixGt] at h
    convert h using 1
    · funext i
      exact hvalImpl i
    · field_simp

theorem matrixDependentEqWedgeD {ξ : Fin n → K} {D : Fin n → Derivation k K K}
    (hξ : IsTranscendenceBasis k ξ) (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0)
    (z : Fin n → K) :
    BombieriLang.matrixDependent D z • wedgeD k n ξ = (∏ i, z i)⁻¹ • wedgeD k n z := by
  rw [wedgeDEqMatrix_2 hξ hD z, smul_smul]
  congr 1
  have h : (Matrix.of fun a i => D a (z i) / z i) =
      Matrix.of fun a i => (z i)⁻¹ * (Matrix.of fun a i => D a (z i)) a i := by
    ext a i
    simp [div_eq_inv_mul]
  rw [BombieriLang.matrixDependent, h, Matrix.det_mul_row, Finset.prod_inv_distrib]


theorem isLogGeneralType {Y₀ Y : Model k K} {s d r P : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {ω : Fin P → Derivation k K K →ₗ[K] K}
    {ε : Fin P → K} (hK : HasTrdeg k K n) (hML : DerivationLinearIndependentCondition_2 Y₀ Y g d n r ω ε) {ξ : Fin n → K}
    {D : Fin n → Derivation k K K} {l : Fin (n + 1) → Fin (Y.M + 1) → (Fin (n + 1) → Fin P) → k}
    {ζ : K} (hN : IsTranscendenceBasisConjIdentity Y.x ω ε ξ D l ζ) {m j : ℕ} {w : K} (hjm : j < m) (hw : w ≠ 0)
    (hS : WittVectorMvPolynomialCondition k Y.x ξ ((r + 1) * m) j w) : IsLogGeneralType g d Y₀.x n := by
  obtain ⟨hξ, hD, hζ, pairInProof_27, -⟩ := hN
  set T : PluriForm k K n m := PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n ξ with hT
  set e : Fin (n + 1) → K := Fin.cons 1 ξ with he
  refine ⟨hK, m, fun i => (w * e i * ζ ^ m) • T, ⟨?_, ξ, hξ.1, fun i => ?_⟩, fun i O hO => ?_⟩
  · exact smul_ne_zero (mul_ne_zero (mul_ne_zero hw (by simp [he])) (pow_ne_zero _ hζ))
      (piTensorProductNeZero hξ m)
  · simp only [he, Fin.cons_succ, Fin.cons_zero, smul_smul]
    congr 1
    ring
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => O.valuation (Y.x b)
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (e i)
  have honeImpl : 1 ≤ O.valuation (e i₀) := by simpa [he] using hi₀ 0
  have hNeInProof : e i₀ ≠ 0 := fun h => by simp [h] at honeImpl
  have hxb := Y.x_ne b
  have hy : ∀ a, Y.x a / Y.x b ∈ O := oMembership_15 hxb hb
  obtain ⟨z, hz, hc⟩ := hML.2 O hO b hy
  choose c hOneBound_27 hComputableGt using hc
  set C : K := ∑ a, ∑ α, algebraMap k K (l i₀ a α) * (Y.x a / Y.x b) * c α with hC
  have torsionPoints_3 : C ∈ O :=
    sum_mem fun a _ => sum_mem fun α _ => mul_mem (mul_mem (hO _) (hy a)) (hOneBound_27 α)
  have hkeyImpl : e i₀ * ζ = C * Y.x b ^ (r + 1) * BombieriLang.matrixDependent D z := by
    rw [← pairInProof_27 i₀]
    simp only [conjIdentity, hComputableGt, hC, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
    field_simp
    ring
  have hW : (e i₀ * ζ) • wedgeD k n ξ = (C * Y.x b ^ (r + 1) / ∏ i, z i) • wedgeD k n z := by
    rw [hkeyImpl, mul_smul, matrixDependentEqWedgeD hξ hD z, smul_smul, div_eq_mul_inv]
  have hd : w * Y.x b ^ ((r + 1) * m) * e i / e i₀ ^ m ∈ O := by
    obtain ⟨i', hi'⟩ := hS b O hO
    have hpos : 0 < O.valuation (e i₀ ^ m) := by
      rw [map_pow]
      exact pow_pos (lt_of_lt_of_le zero_lt_one honeImpl) m
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos, map_mul]
    calc O.valuation (w * Y.x b ^ ((r + 1) * m)) * O.valuation (e i)
        ≤ O.valuation (e i₀) ^ j * O.valuation (e i₀) := by
          refine mul_le_mul' (hi'.trans ?_) (hi₀ i)
          rw [map_pow]
          exact pow_le_pow_left₀ zero_le (hi₀ i') j
      _ = O.valuation (e i₀) ^ (j + 1) := (pow_succ _ _).symm
      _ ≤ O.valuation (e i₀) ^ m := pow_le_pow_right₀ honeImpl hjm
      _ = O.valuation (e i₀ ^ m) := (map_pow _ _ _).symm
  have hprodImpl : ∀ (a : K) (v : ⋀[K]^n (Ω[K⁄k])),
      (PiTensorProduct.tprod K fun _ : Fin m => a • v : PluriForm k K n m) =
        a ^ m • PiTensorProduct.tprod K fun _ : Fin m => v := fun a v => by
    have h := (PiTensorProduct.tprod K).map_smul_univ (fun _ : Fin m => a) fun _ => v
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  refine ⟨1, fun _ => w * Y.x b ^ ((r + 1) * m) * e i / e i₀ ^ m * C ^ m, fun _ _ => z,
    fun _ => mul_mem hd (pow_mem torsionPoints_3 m), fun _ _ i' => hz i', ?_⟩
  rw [Fin.sum_univ_one]
  beta_reduce
  have h1 : T = ((e i₀ * ζ) ^ m)⁻¹ • (PiTensorProduct.tprod K fun _ : Fin m =>
      (e i₀ * ζ) • wedgeD k n ξ : PluriForm k K n m) := by
    rw [hprodImpl, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (mul_ne_zero hNeInProof hζ)), one_smul]
  rw [h1, hW, hprodImpl, smul_smul, smul_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have h2 : e i₀ ^ m ≠ 0 := pow_ne_zero _ hNeInProof
  have h3 : ζ ^ m ≠ 0 := pow_ne_zero _ hζ
  rw [pow_mul, mul_pow, div_pow, mul_pow]
  field_simp

end TprodDetMulRowTheory

open TprodDetMulRowTheory

theorem hlocNoethExistsDerivation : ArithmeticHyperbolicCondition_49 := by
  intro hlocNoeth k K _ _ _ _ Y₀ Y n s d r P g ω ε hK hML
  obtain ⟨ξ, D, l, ζ, hN⟩ := existsDerivation_15 hlocNoeth Y ω ε hK hML.1
  exact ⟨ξ, D, l, ζ, hN, fun m j w hjm hw hS => isLogGeneralType hK hML hN hjm hw hS⟩

end Arithmetic.Hyperbolic.Log
