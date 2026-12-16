import P.SpecialClosureComplexity.AuxiliaryModularForms.FinProdFinEquivEnd

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.R
open Matrix Complex Module PureShimura.L PureShimura.AdelicGaloisAction PureShimura.E PureShimura.LT
open InvariantKernel (matrixInProof_8)

section
variable {l m n B B' : ℕ} {ψ ψ' : PrimrecConstCondition m n ℂ}
def IsIntegralIsIntegralAlgebraMap (B : ℕ) (ψ : PrimrecConstCondition m n ℂ) : Prop := ∃ N, 0 < N ∧ N ≤ B ∧ ∀ i j, IsIntegral ℤ (N * ψ i j)
theorem isIntegralInProof_85 (z : ℤ) : IsIntegral ℤ (z : ℂ) := isIntegral_algebraMap
theorem IsIntegralIsIntegralAlgebraMap.le (h : IsIntegralIsIntegralAlgebraMap B ψ) (k : B ≤ B') : IsIntegralIsIntegralAlgebraMap B' ψ := h.imp fun _ u => ⟨u.1, u.2.1.trans k, u.2.2⟩
theorem IsIntegralIsIntegralAlgebraMap.algebraicIndependentEqZero (h : IsIntegralIsIntegralAlgebraMap B ψ) : IsIntegralIsIntegralAlgebraMap B ψᵀ := h.imp fun _ u => ⟨u.1, u.2.1, fun i j => u.2.2 j i⟩
theorem IsIntegralIsIntegralAlgebraMap.mul {χ : PrimrecConstCondition n l ℂ} : IsIntegralIsIntegralAlgebraMap B ψ → IsIntegralIsIntegralAlgebraMap B' χ → IsIntegralIsIntegralAlgebraMap (B * B') (ψ * χ) := fun ⟨N, a, b, c⟩ ⟨N', a', b', c'⟩ =>
  ⟨N * N', Nat.mul_pos a a', Nat.mul_le_mul b b', fun i j => by
    rw [mul_apply, Finset.mul_sum]
    exact IsIntegral.sum _ fun k _ => by rw [Nat.cast_mul, mul_mul_mul_comm]; exact (c i k).mul (c' k j)⟩
theorem castInProof_24 (A : PrimrecConstCondition m n ℤ) : IsIntegralIsIntegralAlgebraMap 1 (A.map Int.cast) := ⟨1, one_pos, le_rfl, fun i j => by simpa using isIntegralInProof_85 (A i j)⟩
theorem onePosLeRfl_3 : IsIntegralIsIntegralAlgebraMap 1 (0 : PrimrecConstCondition m n ℂ) := ⟨1, one_pos, le_rfl, fun i j => by simpa using isIntegral_zero⟩
theorem sumMembership_58 {κ : Type} {s : Finset κ} {f : κ → PrimrecConstCondition m n ℂ} (h : ∀ i ∈ s, IsIntegralIsIntegralAlgebraMap B (f i)) (b : 0 < B) (c : s.card ≤ l) :
    IsIntegralIsIntegralAlgebraMap (B ^ l) (∑ i ∈ s, f i) := by
  choose! N a1 a2 a3 using h
  refine ⟨∏ i ∈ s, N i, Finset.prod_pos a1, (Finset.prod_le_pow_card _ _ _ a2).trans (Nat.pow_le_pow_right b c), fun i j => ?_⟩
  rw [Matrix.sum_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun k u => (Finset.dvd_prod_of_mem N u).elim fun c e => ?_
  rw [e, Nat.cast_mul, mul_right_comm]
  exact (a3 k u i j).mul (isIntegralInProof_85 c)
theorem existsMatrix_22 (A : PrimrecConstCondition m n ℚ) : ∃ B, IsIntegralIsIntegralAlgebraMap B (matrixInProof_8 A) := by
  obtain ⟨d, Z, -, p, e, -⟩ := existsElimInl_2 A A
  exact ⟨d, d, p, le_rfl, fun i j => (show ((Z i j : ℤ) : ℂ) = d * (A i j : ℂ) by
    exact_mod_cast (show ((Z i j : ℤ) : ℚ) = d * A i j from congrFun₂ e i j)) ▸ isIntegralInProof_85 _⟩
theorem IsIntegralIsIntegralAlgebraMap.evalLePow (h : IsIntegralIsIntegralAlgebraMap B ψ') {a b : ℕ} (p : 0 < a) (e : (a : ℂ) • ψ = (b : ℂ) • ψ') : IsIntegralIsIntegralAlgebraMap (B * a) ψ := h.elim fun N u =>
  ⟨N * a, Nat.mul_pos u.1 p, Nat.mul_le_mul_right a u.2.1, fun i j => by
    rw [Nat.cast_mul, mul_assoc, show a * ψ i j = b * ψ' i j from congrFun₂ e i j, mul_left_comm]
    exact (isIntegralInProof_85 b).mul (u.2.2 i j)⟩
end

variable {n n' : ℕ} {L : LieLattice n} {L' : LieLattice n'} {S : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} {S' : Submodule ℂ (MatrixMvPolynomialCondition n' ℂ)} {P : FlipCondition n ℂ}
  {e : FlipCondition n' ℂ} {A : PrimrecConstCondition n' n ℂ}
theorem charpolyIff (M : FlipCondition n ℂ) (z : ℂ) : z ∈ M.charpoly.roots ↔ ∃ v ≠ 0, M *ᵥ v = z • v := by
  rw [Polynomial.mem_roots M.charpoly_monic.ne_zero, Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, scalar_apply, diagonal_const_mulVec, sub_eq_zero, eq_comm]
theorem finrankLeNcard (M : FlipCondition n ℂ) : M.charpoly.roots.card ≤ n :=
  (Polynomial.card_roots' _).trans_eq (M.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n))
theorem withTopLtAdd {x a b v : M.G L} (t : IsSl2Triple x a b) {k : ℤ} (d : v ≠ 0) (u : ⁅x, v⁆ = (k : ℂ) • v) : k < 2 * n := by
  classical
  refine lt_of_not_ge fun w => Nat.not_succ_le_self n ((Finset.card_range _).ge.trans ((Finset.card_le_card_of_injOn
    (fun i : ℕ => ((k - 2 * i : ℤ) : ℂ)) (fun i m => Multiset.mem_toFinset.2 ((charpolyIff (ad L ℂ x) _).2 ?_)) fun i _ j _ e => by
      have := Int.cast_injective e; omega).trans ((Multiset.toFinset_card_le _).trans (finrankLeNcard _))))
  replace m : i < n + 1 := Finset.mem_range.1 m
  induction i with
  | zero => exact ⟨v, d, u.trans (congrArg (· • v) (by simp))⟩
  | succ i ih =>
    obtain ⟨y, y0Impl, y1Impl⟩ : ∃ y : M.G L, y ≠ 0 ∧ ⁅x, y⁆ = ((k - 2 * i : ℤ) : ℂ) • y := ih (by omega)
    refine ⟨(⁅b, y⁆ : M.G L), fun z => ?_, show ⁅x, ⁅b, y⁆⁆ = ((k - 2 * (i + 1 : ℕ) : ℤ) : ℂ) • ⁅b, y⁆ from ?_⟩
    · obtain ⟨c, h⟩ := IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := t.symm) (μ := -((k - 2 * i : ℤ) : ℂ))
        ⟨y0Impl, by rw [neg_lie, y1Impl, neg_smul], z⟩
      have : -(k - 2 * i) = (c : ℤ) := by exact_mod_cast h
      omega
    · rw [leibniz_lie, t.lie_lie_smul_f ℂ, y1Impl, neg_lie, smul_lie, lie_smul, ← neg_smul, ← add_smul]
      exact congrArg (· • _) (by push_cast; ring)
theorem triImpl {x a b : MatrixMvPolynomialCondition n ℂ} (d : a ≠ 0) (h1 : colIdentity L a b = x) (h2 : colIdentity L x a = a + a) (h3 : colIdentity L x b = -(b + b)) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n * (2 * n) ^ 2 ∧ lamNeZero_2 L x x = m := by
  have t : IsSl2Triple (L := M.G L) x a b := ⟨fun (z : x = 0) => d (by
    rwa [z, colIdentity, valueEqZero, zero_mulVec, ← two_smul ℂ, eq_comm, smul_eq_zero_iff_right two_ne_zero] at h2), h1,
    h2.trans (two_nsmul a).symm, h3.trans (congrArg _ (two_nsmul b).symm)⟩
  have k : ∀ (z : ℂ) v, v ≠ 0 → ad L ℂ x *ᵥ v = z • v → ∃ j ≤ (2 * n) ^ 2, z ^ 2 = (j : ℕ) := fun z v v0 u => by
    obtain ⟨k, rfl⟩ := (M.integralBoundEqMin (V := M.G L) t v0 u).1
    have := withTopLtAdd t v0 u
    have := withTopLtAdd t.symm (k := -k) v0 ((neg_lie _ _).trans ((congrArg _ u).trans (by
      rw [Int.cast_neg]; exact (neg_smul (k : ℂ) v).symm)))
    exact ⟨k.natAbs ^ 2, Nat.pow_le_pow_left (by omega) 2, by
      rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, Int.cast_pow]⟩
  have k' : ∀ μ ∈ (ad L ℂ x * ad L ℂ x).charpoly.roots, ∃ j ≤ (2 * n) ^ 2, μ = (j : ℕ) := fun μ u => by
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq μ two_pos
    obtain ⟨v, v0, w⟩ := (charpolyIff _ _).1 u
    by_cases c : ad L ℂ x *ᵥ v + z • v = 0
    · exact neg_sq z ▸ k (-z) v v0 ((eq_neg_of_add_eq_zero_left c).trans (neg_smul z v).symm)
    · exact k z _ c (by rw [mulVec_add, mulVec_mulVec, w, mulVec_smul, smul_add, smul_smul, sq, add_comm])
  choose! j j1Impl j2Impl using k'
  have u : (4 : ℂ) ∈ (ad L ℂ x * ad L ℂ x).charpoly.roots := (charpolyIff _ _).2 ⟨a, d, by
    rw [← mulVec_mulVec, show _ *ᵥ a = _ from h2, mulVec_add, show _ *ᵥ a = _ from h2]; module⟩
  refine ⟨_, (Nat.pos_of_ne_zero fun z => by simpa [z] using j2Impl 4 u).trans_le (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem j u)),
    (Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 j1Impl)).trans (Nat.mul_le_mul_right _ (by simpa using finrankLeNcard _)), ?_⟩
  rw [lamNeZero_2, traceIdentity, trace_eq_sum_roots_charpoly, Nat.cast_multiset_sum, Multiset.map_map]
  exact congrArg _ ((Multiset.map_id _).symm.trans (Multiset.map_congr rfl j2Impl))
theorem subalgebraValuationSubring.isSl2TripleInProof (h : subalgebraValuationSubring L S P) (s : SubringCoeffCondition L S) : ∃ x a b, P *ᵥ x = x ∧ P *ᵥ a = a ∧ a ≠ 0 ∧ colIdentity L a b = x ∧ colIdentity L x a = a + a ∧
    colIdentity L x b = -(b + b) := by
  obtain ⟨𝔤, _, _, _, _, j, p, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := h.lieSub s
  obtain ⟨_, c⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ 𝔤
  obtain ⟨r, ⟨b⟩⟩ := linearIndependentEqSpan c
  obtain ⟨i⟩ : Nonempty (Fin r) := not_isEmpty_iff.1 fun _ => LieAlgebra.IsSimple.non_abelian ℂ (L := 𝔤) ⟨fun x y => by
    simpa [Set.range_eq_empty] using b.span_ef.ge (LieSubalgebra.mem_top ⁅x, y⁆)⟩
  have t := b.sl2 i
  exact ⟨j (b.h i), j (b.e i), j (b.f i), by rw [← j2Impl, j1Impl], by rw [← j2Impl, j1Impl], fun z => t.e_ne_zero (by rw [← j1Impl (b.e i), z, map_zero]),
    by rw [← hValuationSubringGtPowerSeries, t.2], by rw [← hValuationSubringGtPowerSeries, t.3, two_nsmul, map_add], by rw [← hValuationSubringGtPowerSeries, t.4, two_nsmul, map_neg, map_add]⟩
theorem fderivIdentity (s : SubringCoeffCondition L S) (s' : SubringCoeffCondition L' S') (h : subalgebraValuationSubring L S P) (h' : subalgebraValuationSubring L' S' e) (a1 : ∀ a b, A *ᵥ colIdentity L a b = colIdentity L' (A *ᵥ a) (A *ᵥ b))
    (a2 : ∀ a ∈ S, A *ᵥ a ∈ S') (a3 : ∀ b, ∃ a ∈ S, (e * A) *ᵥ a = e *ᵥ b) (d : e * A * P ≠ 0) {κ : FlipCondition n ℂ} {κ' : FlipCondition n' ℂ}
    (k : isKillingDistinct L ℂ * κ = 1) (k' : κ' * isKillingDistinct L' ℂ = 1) : (∀ a ∈ S, (e * A) *ᵥ a = (e * A) *ᵥ P *ᵥ a) ∧ ∃ g : PrimrecConstCondition n n' ℂ, g * e = g ∧
      P * g = g ∧ g * (e * A * P) = P ∧ ∃ m m' : ℕ, 0 < m ∧ m ≤ n * (2 * n) ^ 2 ∧ (m : ℂ) • P = (m' : ℂ) • (g * κ' * (gᵀ * isKillingDistinct L ℂ)) := by
  have f1 : ∀ a ∈ S, ∀ b, (e * A) *ᵥ colIdentity L a b = colIdentity L' ((e * A) *ᵥ a) ((e * A) *ᵥ b) := fun a u b => by
    simp only [← mulVec_mulVec, a1, h'.hom s' (s'.sub _ (a2 a u))]
  have f2 : ∀ a, e *ᵥ (e * A) *ᵥ a = (e * A) *ᵥ a := fun a => by rw [← mulVec_mulVec, h'.eeImpl]
  generalize e * A = f at a3 d f1 f2
  obtain ⟨v, v0⟩ : ∃ v, f *ᵥ P *ᵥ v ≠ 0 := not_forall.1 fun z => d (ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, z, zero_mulVec])
  have f3Impl : ∀ b, P *ᵥ b = b → f *ᵥ b = 0 → b = 0 := fun b u w => by_contra fun z => v0 (h.min (LinearMap.ker f.mulVecLin)
    (fun a u b (w : f *ᵥ b = 0) _ => (f1 a u b).trans (by rw [w, colIdentity, mulVec_zero])) b w u z v)
  have f4 : ∀ w, ∃ b, f *ᵥ P *ᵥ b = e *ᵥ w := h'.min (LinearMap.range (f.mulVecLin.comp P.mulVecLin)) (fun a u _ ⟨b, w⟩ t =>
    (a3 a).elim fun c o => ⟨colIdentity L c b, show f *ᵥ P *ᵥ _ = _ by
      rw [h.specIdentity_2 s (s.sub c o.1), f1 c o.1, o.2, h'.arithmeticActionImpl s' (s'.sub a u) t, ← w]; rfl⟩) _ ⟨v, rfl⟩ (f2 _) v0
  obtain ⟨g, g1, g2, continuousLinearMapInProof⟩ : ∃ g : PrimrecConstCondition n n' ℂ, g * e = g ∧ P * g = g ∧ f * g = e := by
    choose r hr using fun i => f4 (Pi.single i 1)
    refine ⟨P * (of r)ᵀ * e, by rw [Matrix.mul_assoc, h'.id], by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.id], ?_⟩
    rw [← Matrix.mul_assoc, show f * (P * (of r)ᵀ) = e from ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_single_one]; exact hr i, h'.id]
  have subgroupInProof_2 : g * (f * P) = P := ext_iff_mulVec.2 fun w => sub_eq_zero.1 (f3Impl _ (by
    rw [mulVec_sub, h.eeImpl, mulVec_mulVec, ← Matrix.mul_assoc, g2]) (by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, continuousLinearMapInProof, ← mulVec_mulVec, ← mulVec_mulVec, f2, sub_self]))
  have t1 : ∀ a b, lamNeZero_2 L ((P * κ * (fᵀ * isKillingDistinct L' ℂ * f)) *ᵥ b) a = lamNeZero_2 L' (f *ᵥ b) (f *ᵥ P *ᵥ a) := fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.mulBoundInProof, lamNeZero_2, traceIdentityTraceMulCommEq, mulVec_mulVec _ (isKillingDistinct L ℂ), k, one_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, traceIdentityTraceMulCommEq]
  obtain ⟨z, t2⟩ := h.detEqMatrix_2 (P * κ * (fᵀ * isKillingDistinct L' ℂ * f)) fun b u => ⟨by
    rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, h.id], fun a w => s.ext fun c => by
      rw [t1, f1 a w, lamNeZero_2, lamNeZero_2, vecMulTransposeDotProductMulVecEq, vecMulTransposeDotProductMulVecEq, ← lamNeZero_2, ← lamNeZero_2, t1, ← colIdentity, ← colIdentity, h.specIdentity_2 s (s.sub a w), f1 a w]⟩
  have t3Impl : ∀ a b, lamNeZero_2 L' (f *ᵥ P *ᵥ b) (f *ᵥ P *ᵥ a) = z * lamNeZero_2 L (P *ᵥ b) a := fun a b => by
    rw [← t1, mulVec_mulVec, t2, smul_mulVec, lamNeZero_2, smul_dotProduct, smul_eq_mul]
  have univPiFinset : isKillingDistinct L' ℂ * (f * P) = z • (gᵀ * isKillingDistinct L ℂ) := Matrix.ext fun i j => by
    have := t3Impl (Pi.single j 1) (g *ᵥ Pi.single i 1)
    rw [mulVec_mulVec _ P, g2, mulVec_mulVec _ f, continuousLinearMapInProof, h'.mulBoundInProof, f2, lamNeZero_2, lamNeZero_2, ← vecMul_transpose g, ← dotProduct_mulVec] at this
    simp only [mulVec_mulVec] at this
    simp only [single_dotProduct, one_mul, mulVec_single_one] at this
    exact this
  obtain ⟨x, a, b, x1, x2Impl, powBoundInProof_2, powBoundInProof_8, valuePos_6, powBoundAddBoundLe⟩ := h.isSl2TripleInProof s
  obtain ⟨m, m1, prodEqMul, maxLeMaxRightMap⟩ := triImpl powBoundInProof_2 powBoundInProof_8 valuePos_6 powBoundAddBoundLe
  obtain ⟨m', -, -, modelInProof⟩ := triImpl (L := L') (x := f *ᵥ x) (b := f *ᵥ b) (mt (f3Impl a x2Impl) powBoundInProof_2) (by rw [← f1 a (x2Impl ▸ h.le a), powBoundInProof_8])
    (by rw [← f1 x (x1 ▸ h.le x), valuePos_6, mulVec_add]) (by rw [← f1 x (x1 ▸ h.le x), powBoundAddBoundLe, mulVec_neg, mulVec_add])
  refine ⟨fun a u => sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (h'.xEqZero_6 s' (f2 _) fun w t => (f4 w).elim fun c o => ?_)),
    g, g1, g2, subgroupInProof_2, m, m', m1, prodEqMul, ?_⟩
  · rw [← t, ← o, ← f1 _ (h.le c), colIdentity, mulVecDotProductEq, subIdentity, sub_mulVec, ← colIdentity, h.arithmeticActionImpl s (s.sub a u) (h.eeImpl c), sub_self, neg_zero, mulVec_zero]
  · have := t3Impl x x
    rw [x1, maxLeMaxRightMap, modelInProof, mul_comm] at this
    rw [this, mul_smul, ← Matrix.mul_smul (g * κ'), ← univPiFinset, Matrix.mul_assoc g, ← Matrix.mul_assoc κ', k', Matrix.one_mul, subgroupInProof_2]

variable {D : Dt} {U : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ}
theorem ofRealIdentity_7 {a b c : ℕ} (A : PrimrecConstCondition a b ℚ) (B : PrimrecConstCondition b c ℚ) : matrixInProof_8 (A * B) = matrixInProof_8 A * matrixInProof_8 B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem matrixEqOne_44 (D : Dt) : isKillingDistinct D.L ℂ * matrixInProof_8 (isKillingDistinct D.L ℚ)⁻¹ = 1 := by
  rw [show isKillingDistinct D.L ℂ = matrixInProof_8 (isKillingDistinct D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← ofRealIdentity_7,
    mul_nonsing_inv _ (detNeZero D.mem).isUnit]
  exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem integralBound_7 {m : ℕ} {A B : PrimrecConstCondition m D.n ℂ} (h : ∀ a ∈ U, A *ᵥ linearMapCompLeft D.n a = B *ᵥ linearMapCompLeft D.n a) : ∀ a ∈ integralBound U, A *ᵥ a = B *ᵥ a :=
  (integralBoundLeLinearMap (S := LinearMap.eqLocus A.mulVecLin B.mulVecLin)).2 h
theorem denDvdQ (o : D.SubSubmoduleCondition U y) (s : SubringCoeffCondition D.L (integralBound U)) {B : ℕ} (b : 0 < B) (h : ∀ P, subalgebraValuationSubring D.L (integralBound U) P → IsIntegralIsIntegralAlgebraMap B P) :
    ∃ N ≤ B ^ D.n, D.MatrixSubmoduleCondition U N := by
  obtain ⟨T, t0, t1, t2⟩ := s.mulEqSubring
  obtain ⟨N, n1, n2Impl, toNNRealSubmodule⟩ := sumMembership_58 (f := id) (fun P u => h P ((t1 P).1 u)) b t0
  refine ⟨N, n2Impl, n1, fun a => ?_⟩
  obtain ⟨v, v1, v2⟩ := subEqZero_6 U (fun _ => TorCondition.wEqZero o) (zeroLocusGt a)
  have e1 : ∀ x ∈ integralBound U, lamNeZero_2 D.L (linearMapCompLeft D.n (zeroLocusGt a - v)) x = 0 := fun x u => (toBilin'_apply' _ _ _).symm.trans
    ((integralBoundLeLinearMap (S := LinearMap.ker (toBilin' (isKillingDistinct D.L ℂ) _))).2 (fun c w => (toBilin'_apply' _ _ _).trans (by
      simpa [linearMapCompLeft, isKillingDistinct, mulVec, dotProduct] using congrArg (Rat.cast (K := ℂ)) (v2 c w))) u)
  have e2 : (∑ P ∈ T, id P) *ᵥ linearMapCompLeft D.n (zeroLocusGt a) = linearMapCompLeft D.n v := by
    rw [sum_mulVec, ← t2 _ (qParamIff v1)]
    exact Finset.sum_congr rfl fun P u => sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (s.mulEqZero fun x => (((t1 P).1 u).mulBoundInProof _ _).trans
      (map_sub (linearMapCompLeft D.n) _ _ ▸ e1 _ (((t1 P).1 u).le x))))
  have e3Impl : ∀ i, ∃ z : ℤ, (z : ℚ) = N * v i := fun i => IsIntegrallyClosed.isIntegral_iff.1
    ((isIntegral_algHom_iff ((Algebra.ofId ℚ ℂ).restrictScalars ℤ) (algebraMap ℚ ℂ).injective).1
      (show IsIntegral ℤ (algebraMap ℚ ℂ (N * v i)) by
      rw [map_mul, map_natCast, show algebraMap ℚ ℂ (v i) = _ from (congrFun e2 i).symm, mulVec, dotProduct, Finset.mul_sum]
      exact IsIntegral.sum _ fun j _ => mul_assoc (N : ℂ) _ _ ▸ (toNNRealSubmodule i j).mul ((congrArg _ (Rat.cast_intCast (α := ℂ) (a j))).mpr
        (isIntegralInProof_85 (a j)))))
  choose z hz using e3Impl
  have e4 : zeroLocusGt z = (N : ℚ) • v := funext hz
  exact ⟨z, e4 ▸ U.smul_mem _ v1, fun x u => by rw [e4, ← smul_sub, smul_dotProduct, v2 x u, smul_zero]⟩

end PureShimura.SpecialClosureComplexity.R
