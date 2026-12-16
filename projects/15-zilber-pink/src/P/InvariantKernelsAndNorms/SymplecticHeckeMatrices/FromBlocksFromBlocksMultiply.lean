import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ToRToBlocks
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.hMap_24
open Matrix SiegelModularVarieties
open InvariantKernel (traceLeMul TrdegOverCondition SubmoduleMvPolynomialCondition_2)
variable {κ ι ν μ R R' : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [CommRing R] [CommRing R'] {g g' m N N' : ℕ}
section
variable {Ψ M M' A A' E E' : Matrix κ κ R} {S T : Matrix (idealMvPowerSeries_2 g) κ R} {S' T' : Matrix κ (idealMvPowerSeries_2 g) R} {φ φ' : matrixSymplecticGroup g R}
def castAddInProof_2 (Ψ M M' : Matrix κ κ R) : Prop := Mᵀ * Ψ = Ψ * M'
theorem castAddInProof_2.mul (a : castAddInProof_2 Ψ M M') (b : castAddInProof_2 Ψ A A') : castAddInProof_2 Ψ (M * A) (A' * M') := by
  rw [castAddInProof_2, transpose_mul, mul_assoc, a, ← mul_assoc, b, mul_assoc]
theorem castAddInProof_2.ackMembership : castAddInProof_2 Ψ 1 1 := by simp [castAddInProof_2]
theorem castAddInProof_2.intermediateFieldGt (a : castAddInProof_2 Ψ M M') (b : castAddInProof_2 Ψ A A') : castAddInProof_2 Ψ (M - A) (M' - A') := by rw [castAddInProof_2, transpose_sub, sub_mul, mul_sub, a, b]
theorem castAddInProof_2.pow (a : castAddInProof_2 Ψ M M') (k : ℕ) : castAddInProof_2 Ψ (M ^ k) (M' ^ k) := by
  induction k with
  | zero => exact .ackMembership
  | succ k ih => rw [pow_succ, pow_succ']; exact ih.mul a
theorem addIff_9 : castAddInProof_2 Ψ M (-M) ↔ Mᵀ * Ψ + Ψ * M = 0 := by rw [castAddInProof_2, mul_neg, eq_neg_iff_add_eq_zero]
theorem castAddInProof_2.fromBlocksIdentity {Φ B B' : Matrix ι ι R} (a : castAddInProof_2 Ψ M M') (b : Bᵀ * Φ = Φ * B') : (fromBlocks M 0 0 B)ᵀ * fromBlocks Ψ 0 0 (-Φ) =
    fromBlocks Ψ 0 0 (-Φ) * fromBlocks M' 0 0 B' := by simp [fromBlocks_transpose, fromBlocks_multiply, show _ = _ from a, b]
theorem traceIdentity_10 (a : castAddInProof_2 (J (Fin g) R) φ φ') : traceLeMul φ = (φ' * φ).trace := by
  rw [traceLeMul, mul_assoc (J (Fin g) R), a, ← mul_assoc, J_squared, neg_mul, neg_mul, one_mul, trace_neg, neg_neg]
theorem mapNegAddMonoidHomEq (f : R →+* R') (φ : matrixSymplecticGroup g R) : traceLeMul (φ.map f) = f (traceLeMul φ) := by
  rw [traceLeMul, traceLeMul, map_neg, AddMonoidHom.map_trace, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, map_J, transpose_map]
theorem powIdentity_252 (c : R) (φ : matrixSymplecticGroup g R) : traceLeMul (c • φ) = c ^ 2 * traceLeMul φ := by simp [traceLeMul, sq, mul_assoc]
theorem fromBlocksEqTrace (A : Matrix κ κ R) (B : Matrix ι ι R) : (fromBlocks A 0 0 B).trace = A.trace + B.trace := by
  simp [trace, Fintype.sum_sum_type]
variable (Ψ E S S') in
structure subringInProof_4 : Prop where
  i : S * S' = 1
  e : S' * S = E
  a : S'ᵀ * Ψ = -(J (Fin g) R * S)
  b : Sᵀ * J (Fin g) R = -(Ψ * S')
variable (F : subringInProof_4 Ψ E S S') (F' : subringInProof_4 Ψ E' T T')
include F
theorem subringInProof_4.map (f : R →+* R') : subringInProof_4 (Ψ.map f) (E.map f) (S.map f) (S'.map f) :=
  ⟨by rw [← Matrix.map_mul, F.i, Matrix.map_one _ (map_zero f) (map_one f)], by rw [← Matrix.map_mul, F.e],
    by rw [← transpose_map, ← Matrix.map_mul, F.a, Matrix.map_neg _ (map_neg f), Matrix.map_mul, map_J],
    by rw [← transpose_map, ← map_J _ f, ← Matrix.map_mul, F.b, Matrix.map_neg _ (map_neg f), Matrix.map_mul]⟩
theorem subringInProof_4.submatrixIdentity : S * E = S := by rw [← F.e, ← Matrix.mul_assoc, F.i, Matrix.one_mul]
theorem subringInProof_4.r : E * S' = S' := by rw [← F.e, Matrix.mul_assoc, F.i, Matrix.mul_one]
theorem subringInProof_4.mul : T * M * S' * (S * A * T') = T * (M * E * A) * T' := by simp only [← F.e, Matrix.mul_assoc]
theorem subringInProof_4.algebraicIndependentEqZero : (S * M * S').trace = (M * E).trace := by rw [trace_mul_cycle, F.e, trace_mul_comm]
theorem subringInProof_4.q : S'ᵀ * (Ψ * M * E) * S' = -(J (Fin g) R * (S * M * S')) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, F.r, Matrix.mul_assoc, ← Matrix.mul_assoc, F.a, Matrix.neg_mul, Matrix.mul_assoc,
    Matrix.mul_assoc]
include F'
theorem subringInProof_4.ext : T * M * S' = T * A * S' ↔ E' * M * E = E' * A * E :=
  ⟨fun h => by simpa only [← F.e, ← F'.e, Matrix.mul_assoc] using congrArg (T' * · * S) h, fun h => by
    have := congrArg (T * · * S') h
    simp only [← Matrix.mul_assoc, F'.submatrixIdentity] at this
    simpa only [Matrix.mul_assoc, F.r] using this⟩
theorem subringInProof_4.countableLeIntermediateField (a : castAddInProof_2 Ψ M M') : castAddInProof_2 (J (Fin g) R) (T * M * S') (S * M' * T') := by
  rw [castAddInProof_2, transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, F'.b, Matrix.mul_neg, ← Matrix.mul_assoc Mᵀ, a,
    Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, F.a]
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
theorem subringInProof_4.traceLeMul (a : castAddInProof_2 Ψ M M') : traceLeMul (T * M * S') = (M' * E' * M * E).trace := by rw [traceIdentity_10 (F.countableLeIntermediateField F' a), F'.mul, F.algebraicIndependentEqZero]
end
open scoped MatrixOrder in
theorem aIdentity {Ψ w w' M M' : Matrix κ κ ℝ} (h : (Ψ * w).PosDef) (h' : (Ψ * w').PosDef) (c : M * w = w' * M) (a : castAddInProof_2 Ψ M M') :
    0 ≤ (M' * M).trace ∧ ((M' * M).trace = 0 → M = 0) := by
  obtain ⟨P, P', i, e⟩ : ∃ P P' : Matrix κ κ ℝ, P * P' = 1 ∧ Ψ * w = Pᵀ * P :=
    let ⟨P, ⟨u, a⟩, b⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.isStrictlyPositive
    ⟨P, ↑u⁻¹, a ▸ u.mul_inv, b⟩
  have u : w * P' * (P'ᵀ * Ψ) = 1 := mul_eq_one_comm.1 (by
    rw [mul_assoc, ← mul_assoc Ψ, e, mul_assoc, i, mul_one, ← transpose_mul, i, transpose_one])
  have s := h'.posSemidef.conjTranspose_mul_mul_same (M * P')
  have t : ((M * P')ᴴ * (Ψ * w') * (M * P')).trace = (M' * M).trace := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, show P'ᵀ * Mᵀ * (Ψ * w') * (M * P') = P'ᵀ * (Mᵀ * Ψ) * (w' * M) * P' by
      simp only [mul_assoc], a, ← c, show P'ᵀ * (Ψ * M') * (M * w) * P' = P'ᵀ * Ψ * (M' * M) * (w * P') by simp only [mul_assoc],
      trace_mul_cycle, u, one_mul]
  refine ⟨t ▸ s.trace_nonneg, fun z => ?_⟩
  rw [← mul_one M, ← mul_eq_one_comm.1 i, ← mul_assoc, show M * P' = 0 from Matrix.ext fun k j => by_contra fun n =>
    (h'.dotProduct_mulVec_pos (x := ((M * P') · j)) fun e => n (congrFun e k)).ne' (by
      have := congrFun₂ (s.trace_eq_zero_iff.1 (t.trans z)) j j
      rwa [mul_assoc] at this), zero_mul]
theorem zMemRange {Ψ w w' M M' E : Matrix κ κ ℝ} (h : (Ψ * w).PosDef) (h' : (Ψ * w').PosDef) (c : M * w = w' * M) (a : castAddInProof_2 Ψ M M')
    (i : E * E = E) (b : castAddInProof_2 Ψ E E) (d : Commute E w) : (M' * M * E).trace ≤ (M' * M).trace := by
  have := (aIdentity h h' (by rw [mul_assoc, ((Commute.one_left w).sub_left d).eq, ← mul_assoc, c, mul_assoc]) (a.mul (castAddInProof_2.ackMembership.intermediateFieldGt b))).1
  rwa [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, (IsIdempotentElem.one_sub i).eq, ← mul_assoc, mul_sub, mul_one, trace_sub,
    sub_nonneg] at this
abbrev fderivEqZero (A : Matrix ν μ ℚ) : Matrix ν μ ℝ := A.map (Rat.castHom ℝ)
abbrev zeroLocusGt (A : Matrix ν μ ℤ) : Matrix ν μ ℚ := A.map (Int.castRingHom ℚ)
theorem injectiveMatrix_31 : Function.Injective (fderivEqZero : Matrix ν μ ℚ → _) := Matrix.map_injective Rat.cast_injective
theorem injectiveMatrix : Function.Injective (zeroLocusGt : Matrix ν μ ℤ → _) := Matrix.map_injective Int.cast_injective
def Z (A : Matrix ν μ ℚ) : Prop := ∀ i j, A i j ∈ (⊥ : Subring ℚ)
theorem Z.ex {A : Matrix ν μ ℚ} (h : Z A) : ∃ K, zeroLocusGt K = A := by
  choose K k using fun i j => Subring.mem_bot.1 (h i j)
  exact ⟨of K, Matrix.ext k⟩
theorem zzImpl (K : Matrix ν μ ℤ) : Z (zeroLocusGt K) := fun _ _ => intCast_mem _ _
theorem Z.mul {A : Matrix ν ι ℚ} {B : Matrix ι μ ℚ} (a : Z A) (b : Z B) : Z (A * B) := fun i j =>
  sum_mem fun k _ => mul_mem (a i k) (b k j)
theorem z1Impl : Z (1 : Matrix κ κ ℚ) := fun i j => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem Z.fromBlocksIdentity {ν' μ' : Type} {A : Matrix ν μ ℚ} {B : Matrix ν' μ' ℚ} (a : Z A) (b : Z B) : Z (fromBlocks A 0 0 B) := by
  rintro (i | i) (j | j)
  exacts [a i j, zero_mem _, zero_mem _, b i j]
theorem valuationIffMul {α : Matrix ν μ ℚ} : TrdegOverCondition N α ↔ ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ Z ((q : ℚ) • α) :=
  exists_congr fun q => and_congr_right fun q0 => and_congr_right fun _ => forall₂_congr fun i j => by
    rw [Subring.mem_bot, Matrix.smul_apply, smul_eq_mul]
    refine ⟨fun ⟨k, h⟩ => ⟨(α i j).num * k, by rw [h]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩, fun ⟨z, h⟩ => ?_⟩
    have : α i j = Rat.divInt z q := by
      rw [Rat.divInt_eq_div, h, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne')]
    exact Int.natCast_dvd_natCast.1 (this ▸ Rat.den_dvd z q)
theorem submoduleMatrixNoethLe {α : Matrix ν μ ℚ} (h : TrdegOverCondition N α) (l : N ≤ N') : TrdegOverCondition N' α := h.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩
theorem mulEqAdd_9 {α : Matrix ν ι ℚ} {β : Matrix ι μ ℚ} (h : TrdegOverCondition N α) (k : TrdegOverCondition N' β) : TrdegOverCondition (N * N') (α * β) :=
  let ⟨q, a, b, h⟩ := valuationIffMul.1 h; let ⟨p, c, d, k⟩ := valuationIffMul.1 k
  valuationIffMul.2 ⟨q * p, Nat.mul_pos a c, Nat.mul_le_mul b d, by
    rw [Nat.cast_mul, mul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]; exact h.mul k⟩
theorem fromBlocksInProof_4 {ν' μ' : Type} {α : Matrix ν μ ℚ} {β : Matrix ν' μ' ℚ} (h : TrdegOverCondition N α) (k : Z β) : TrdegOverCondition N (fromBlocks α 0 0 β) :=
  let ⟨q, a, b, h⟩ := valuationIffMul.1 h
  valuationIffMul.2 ⟨q, a, b, by rw [fromBlocks_smul, smul_zero, smul_zero]; exact h.fromBlocksIdentity fun i j => mul_mem (natCast_mem _ q) (k i j)⟩
theorem mIdentity_36 {τ τ' : Pt g} (h : τ ∈ pNeEval g) (h' : τ' ∈ pNeEval g) {M : matrixSymplecticGroup g ℚ} (c : fderivEqZero M * ofRealIdentity τ = ofRealIdentity τ' * fderivEqZero M) :
    0 ≤ traceLeMul M ∧ (traceLeMul M = 0 → M = 0) := by
  have a : castAddInProof_2 (J (Fin g) ℝ) (fderivEqZero M) (-(J (Fin g) ℝ * ((fderivEqZero M)ᵀ * J (Fin g) ℝ))) := by rw [castAddInProof_2, mul_neg, ← mul_assoc, J_squared]; simp
  have := aIdentity (Ψ := -J (Fin g) ℝ) (neg_mul (J (Fin g) ℝ) _ ▸ ((coefficientNormInProof_2 g).1 τ h).2.2.1) (neg_mul (J (Fin g) ℝ) _ ▸ ((coefficientNormInProof_2 g).1 τ' h').2.2.1) c
    (show castAddInProof_2 _ _ _ by rw [castAddInProof_2, mul_neg, neg_mul]; exact congrArg _ a)
  rw [← traceIdentity_10 a, mapNegAddMonoidHomEq] at this
  exact ⟨Rat.cast_nonneg.1 this.1, fun z => injectiveMatrix_31 ((this.2 (by rw [z, map_zero])).trans (Matrix.map_zero _ (map_zero _)).symm)⟩
theorem small {τ τ' : Pt g} (h : τ ∈ pNeEval g) (h' : τ' ∈ pNeEval g) {M A K : matrixSymplecticGroup g ℚ} {d s : ℚ} (c : fderivEqZero M * ofRealIdentity τ = ofRealIdentity τ' * fderivEqZero M)
    (c' : fderivEqZero A * ofRealIdentity τ = ofRealIdentity τ' * fderivEqZero A) (e : M - A = d • K) (k : Z K) (b : traceLeMul M ≤ s) (b' : traceLeMul A ≤ s) (l : 4 * s < d ^ 2) : M = A := by
  obtain ⟨K, rfl⟩ := k.ex
  have p := (mIdentity_36 h h' (M := M + A) (by rw [fderivEqZero, Matrix.map_add _ (map_add _), add_mul, mul_add, c, c'])).1
  have q := mIdentity_36 h h' (M := M - A) (by rw [fderivEqZero, Matrix.map_sub _ (map_sub _), sub_mul, mul_sub, c, c'])
  have r : traceLeMul (M - A) + traceLeMul (M + A) = 2 * traceLeMul M + 2 * traceLeMul A := by
    simp only [traceLeMul, transpose_add, transpose_sub, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub]; ring
  refine sub_eq_zero.1 (q.2 (q.1.eq_of_not_lt' fun u => ?_))
  rw [e, powIdentity_252, mapNegAddMonoidHomEq, eq_intCast] at u r
  have : (1 : ℚ) ≤ (traceLeMul K : ℤ) := by exact_mod_cast (Int.cast_pos.1 (pos_of_mul_pos_right u (sq_nonneg d)) : 0 < traceLeMul K)
  nlinarith [sq_nonneg d]
theorem cardEqAlgebraMap {e : FlipCondition m ℚ} (h : e * e = e) : ∃ (U : Matrix (Fin m) (Fin e.rank) ℚ) (V : Matrix (Fin e.rank) (Fin m) ℚ), U * V = e ∧ V * U = 1 := by
  have b := Module.finBasisOfFinrankEq ℚ (LinearMap.range e.mulVecLin) (n := e.rank) rfl
  refine ⟨LinearMap.toMatrix b (Pi.basisFun ℚ _) (Submodule.subtype _), LinearMap.toMatrix (Pi.basisFun ℚ _) b
    e.mulVecLin.rangeRestrict, ?_, ?_⟩ <;> rw [← LinearMap.toMatrix_comp]
  · exact LinearMap.toMatrix'_toLin' e
  · rw [← LinearMap.toMatrix_id b]
    refine congrArg _ (LinearMap.ext ?_)
    rintro ⟨_, x, rfl⟩
    exact Subtype.ext (show e *ᵥ e *ᵥ x = e *ᵥ x by rw [mulVec_mulVec, h])
theorem traceEqRank {e : FlipCondition m ℚ} (h : e * e = e) : e.trace = e.rank := by
  obtain ⟨U, V, a, b⟩ := cardEqAlgebraMap h
  rw [← congrArg trace a, trace_mul_comm, b, trace_one, Fintype.card_fin]
theorem evenRank {e ψ : FlipCondition m ℚ} (h : e * e = e) (s : ψᵀ = -ψ) (d : ψ.det ≠ 0) (j : castAddInProof_2 ψ e e) : Even e.rank := by
  obtain ⟨U, V, a, b⟩ := cardEqAlgebraMap h
  have u : V * ψ⁻¹ * Vᵀ * (Uᵀ * ψ * U) = 1 := by
    rw [show V * ψ⁻¹ * Vᵀ * (Uᵀ * ψ * U) = V * (ψ⁻¹ * ((U * V)ᵀ * ψ)) * U by simp only [transpose_mul, Matrix.mul_assoc], a, j,
      nonsing_inv_mul_cancel_left _ _ d.isUnit, ← congrArg (V * · * U) a, ← Matrix.mul_assoc, b, Matrix.one_mul, b]
  have := det_transpose (Uᵀ * ψ * U)
  rw [transpose_mul, transpose_mul, transpose_transpose, s, Matrix.neg_mul, Matrix.mul_neg, det_neg, ← Matrix.mul_assoc, Fintype.card_fin,
    mul_eq_right₀ (isUnit_det_of_left_inverse u).ne_zero] at this
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 this
theorem sym (h : SubmoduleMvPolynomialCondition_2) (m : ℕ) : ∃ c : ℕ, ∀ (ψ e : FlipCondition m ℚ) g g' B, ψᵀ = -ψ → ψ.det ≠ 0 → TrdegOverCondition B ψ → TrdegOverCondition B ψ⁻¹ → TrdegOverCondition B e → e * e = e →
    castAddInProof_2 ψ e e → e.rank = 2 * g → ∃ S S', subringInProof_4 (g := g + g') (fromBlocks ψ 0 0 (-J (Fin g') ℚ)) (fromBlocks e 0 0 1) S S' ∧
      TrdegOverCondition ((B + 2) ^ c) S ∧ TrdegOverCondition ((B + 2) ^ c) S' := (h m).imp fun c h ψ e g g' B s d b b' b'' i j r => by
  obtain ⟨σ, σ', a1, a2, a3, a4Impl, ackBound_2⟩ := h (-ψ) e g B (by rw [transpose_neg, s]) (s ▸ (det_transpose ψ).trans_ne d)
    (b.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 i j⟩)
    (by rw [← s, ← transpose_nonsing_inv]; exact b'.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩) b'' i
    (by rw [mul_neg, neg_mul, j]) r
  have k1Impl : σ'ᵀ * ψ = -(J (Fin g) ℚ * σ) := by
    rw [← a3, Matrix.mul_assoc, a2, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, ← j, ← Matrix.mul_assoc, ← transpose_mul,
      ← a2, Matrix.mul_assoc, a1, Matrix.mul_one]
  have k2Impl : σᵀ * J (Fin g) ℚ = -(ψ * σ') := by simpa [s] using (congrArg transpose k1Impl).symm
  let P : idealMvPowerSeries_2 (g + g') ≃ idealMvPowerSeries_2 g ⊕ idealMvPowerSeries_2 g' := (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
  have hAddEqFromBlocks : J (Fin (g + g')) ℚ = (fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ)).submatrix P P := Matrix.ext (by
    rintro (a | a) (b | b) <;> obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;> obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b <;>
      simp [P, J, one_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right])
  have l1 : (fromBlocks σ' 0 0 (1 : matrixSymplecticGroup g' ℚ))ᵀ * fromBlocks ψ 0 0 (-J (Fin g') ℚ) =
      -(fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) * fromBlocks σ 0 0 (1 : matrixSymplecticGroup g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, k1Impl]
  have l2Impl : (fromBlocks σ 0 0 (1 : matrixSymplecticGroup g' ℚ))ᵀ * fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) =
      -(fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks σ' 0 0 (1 : matrixSymplecticGroup g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, k2Impl]
  refine ⟨(fromBlocks σ 0 0 1).submatrix P id, (fromBlocks σ' 0 0 1).submatrix id P, ⟨?_, ?_, ?_, ?_⟩,
    (fromBlocksInProof_4 a4Impl z1Impl).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩, (fromBlocksInProof_4 ackBound_2 z1Impl).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩⟩
  · exact (submatrix_mul_equiv _ _ _ (.refl _) _).trans (by simp [fromBlocks_multiply, a1])
  · simp [fromBlocks_multiply, a2]
  · rw [hAddEqFromBlocks, submatrix_mul_equiv]
    exact congrArg (submatrix · P id) l1
  · rw [hAddEqFromBlocks, transpose_submatrix, submatrix_mul_equiv]
    exact congrArg (submatrix · id P) l2Impl

end PureShimura.FixedLocusForms.hMap_24
