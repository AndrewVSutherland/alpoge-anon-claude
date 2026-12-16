import P.ArithmeticHyperbolicity.ModelsAndBlowups.HyperbolicFiniteCondition
import P.ArithmeticHyperbolicity.ModelsAndBlowups.Subst
import P.ArithmeticHyperbolicity.ModelsAndBlowups.ExistsCommutingDualDerivations

noncomputable section

open Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic

namespace RankMatrixRankEqFinrankSpanColsTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem aevalNeZero_2 {m N : ℕ} (B : Fin m → Fin N → K) (hB : LinearIndependent K B) :
    ∃ α : Fin m → Fin N, adjugateEqPerm B α ≠ 0 := by
  classical
  let A : Matrix (Fin m) (Fin N) K := Matrix.of B
  have hrank : A.rank = m := by
    rw [LinearIndependent.rank_matrix (M := A) hB, Fintype.card_fin]
  rw [Matrix.rank_eq_finrank_span_cols] at hrank
  obtain ⟨κ, a, ha, hspImpl, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = m := by
    rw [← finrank_span_eq_card hli, hspImpl, hrank]
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hS : LinearIndependent K (Matrix.of fun i b => B i ((a ∘ e) b)).col :=
    hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hS)).ne_zero

def constantsImpl (E : Derivation k K K) : IntermediateField k K where
  carrier := {z | E z = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Derivation.leibniz, ha, hb]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [ha, hb]
  zero_mem' := by simp
  algebraMap_mem' r := E.map_algebraMap r
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    simp [Derivation.leibniz_inv, ha]

theorem valueEqZero_1473 {ι : Type} (x : ι → K) (hx : IntermediateField.adjoin k (Set.range x) = ⊤)
    (E : Derivation k K K) (h : ∀ i, E (x i) = 0) (z : K) : E z = 0 := by
  have hle : IntermediateField.adjoin k (Set.range x) ≤ constantsImpl E :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  rw [hx] at hle
  exact hle IntermediateField.mem_top

theorem linearIndependentCons (Y : Model k K) {ξ : Fin n → K}
    {D : Fin n → Derivation k K K} (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0) :
    LinearIndependent K (consInProof Y.x D) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcoord : ∀ i, g 0 * Y.x i + ∑ j, g j.succ * D j (Y.x i) = 0 := by
    intro i
    have := congrFun hg i
    simpa [Fin.sum_univ_succ, consInProof] using this
  have h0 : g 0 = 0 := by simpa [Y.x_zero] using hcoord 0
  let E : Derivation k K K := ∑ j, g j.succ • D j
  have hE : ∀ z, E z = ∑ j, g j.succ * D j z := by
    intro z
    simp [E]
  have hEqInProof_43 : ∀ z, E z = 0 :=
    valueEqZero_1473 Y.x Y.adjoin_x E fun i => by simpa [hE, h0] using hcoord i
  have hs : ∀ m : Fin n, g m.succ = 0 := by
    intro m
    have := hEqInProof_43 (ξ m)
    simpa [hE, hD] using this
  intro i
  cases i using Fin.cases with
  | zero => exact h0
  | succ m => exact hs m

def matrixInProof_252 (T : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cons (Fin.cons 1 0) fun j => Fin.cons 0 (T j))

theorem matrixEqDet_10 (T : Matrix (Fin n) (Fin n) K) : (matrixInProof_252 T).det = T.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [matrixInProof_252, Matrix.submatrix]
  rfl

theorem detIdentity_33 {N : ℕ} (x : Fin N → K) (D D' : Fin n → Derivation k K K)
    (T : Matrix (Fin n) (Fin n) K) (hT : ∀ j z, D' j z = ∑ m, T j m * D m z)
    (α : Fin (n + 1) → Fin N) :
    adjugateEqPerm (consInProof x D') α = T.det * adjugateEqPerm (consInProof x D) α := by
  have hmat : (Matrix.of fun a b => consInProof x D' a (α b)) =
      matrixInProof_252 T * Matrix.of fun a b => consInProof x D a (α b) := by
    ext a b
    cases a using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, matrixInProof_252, consInProof]
    | succ j => simp [Matrix.mul_apply, Fin.sum_univ_succ, matrixInProof_252, consInProof, hT]
  rw [adjugateEqPerm, adjugateEqPerm, hmat, Matrix.det_mul, matrixEqDet_10]

end RankMatrixRankEqFinrankSpanColsTheory

open RankMatrixRankEqFinrankSpanColsTheory

theorem hlocNoethExistsCommutingDual : ArithmeticHyperbolicCondition_43 := by
  intro hlocNoeth k K _ _ _ _ n Y hK
  classical
  obtain ⟨hOneIdentity_16, hValueNeZero_17⟩ := hK
  obtain ⟨D0Impl, hD0⟩ := exists_commuting_dual_derivations hValueNeZero_17
  obtain ⟨α0, hα0⟩ := aevalNeZero_2 _ (linearIndependentCons Y hD0)
  let z : Fin (Y.M + 1) × (Fin (n + 1) → Fin (Y.M + 1)) → K := fun p =>
    Y.x p.1 * adjugateEqPerm (consInProof Y.x D0Impl) p.2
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
  have hMatrixGt := detIdentity_33 Y.x D D0Impl T hT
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

end Arithmetic.Hyperbolic
