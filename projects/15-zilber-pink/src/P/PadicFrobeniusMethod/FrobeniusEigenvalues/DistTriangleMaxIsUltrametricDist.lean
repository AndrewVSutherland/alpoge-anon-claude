import P.PadicFrobeniusMethod.FrobeniusProofAssembly.Rules
import P.PureShimuraVarieties.HermitianSymmetricDomains.MvPolynomialIffMatrix
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.LieCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt PureShimura.L
section
variable {n l : ℕ} [hl : Fact l.Prime] {γ : FlipCondition n ℚ_[l]}
theorem rulesInProof_6 : rulesImpl 1 (1 : FlipCondition n ℚ_[l]) := fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp
theorem rulesImpl.add {r : ℝ} {A B : FlipCondition n ℚ_[l]} (h : rulesImpl r A) (h' : rulesImpl r B) : rulesImpl r (A + B) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem rulesImpl.int {r : ℝ} (h : rulesImpl r (γ - 1)) (r1 : r ≤ 1) : rulesImpl 1 γ := sub_add_cancel γ 1 ▸ rulesImpl.add (fun i j => (h i j).trans r1) rulesInProof_6
theorem rulesImpl.mulIdentityLetI {r : ℝ} (h : rulesImpl r (γ - 1)) (tendstoGtAtTop : 0 ≤ r) (r1 : r ≤ 1) (k : ℕ) : rulesImpl r (γ ^ k - 1) := by
  induction k with
  | zero => exact fun i j => by simpa using tendstoGtAtTop
  | succ k ih =>
    rw [show γ ^ (k + 1) - 1 = γ * (γ ^ k - 1) + (γ - 1) by rw [pow_succ']; noncomm_ring]
    exact (one_mul r ▸ (h.int r1).mul ih one_pos.le tendstoGtAtTop).add h
theorem aMemIntermediateField {r : ℝ} (h : rulesImpl r (γ - 1)) (tendstoGtAtTop : 0 ≤ r) (r1 : r ≤ 1) (m : ℕ) : rulesImpl (r * r) (γ ^ m - 1 - (m : ℚ_[l]) • (γ - 1)) ∧
    rulesImpl (r * r) (∑ i ∈ Finset.range m, γ ^ i - (m : ℚ_[l]) • 1 - (m.choose 2 : ℚ_[l]) • (γ - 1)) := by
  induction m with
  | zero => exact ⟨fun i j => by simpa using mul_nonneg tendstoGtAtTop tendstoGtAtTop, fun i j => by simpa using mul_nonneg tendstoGtAtTop tendstoGtAtTop⟩
  | succ m ih =>
    constructor
    · rw [show γ ^ (m + 1) - 1 - ((m + 1 : ℕ) : ℚ_[l]) • (γ - 1) = (γ ^ m - 1 - (m : ℚ_[l]) • (γ - 1)) + (γ ^ m - 1) * (γ - 1) by
        rw [pow_succ, Nat.cast_succ, add_smul, one_smul, sub_mul, mul_sub, mul_one, one_mul]; abel]
      exact ih.1.add ((h.mulIdentityLetI tendstoGtAtTop r1 m).mul h tendstoGtAtTop tendstoGtAtTop)
    · convert ih.2.add ih.1 using 1
      rw [Finset.sum_range_succ, Nat.choose_succ_succ' m 1, Nat.choose_one_right, Nat.cast_succ, Nat.cast_add, add_smul, add_smul,
        one_smul]
      abel
theorem vEqZero_30 (h2 : 2 < l) (h : rulesImpl ‖(l : ℚ_[l])‖ (γ - 1)) {m : ℕ} (hm : m.Prime) {v : MatrixMvPolynomialCondition n ℚ_[l]}
    (e : (∑ i ∈ Finset.range m, γ ^ i) *ᵥ v = 0) : v = 0 := by
  have r1 : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
  have m0 : 0 < ‖(m : ℚ_[l])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hm.ne_zero)
  obtain ⟨a, b⟩ : ‖(l : ℚ_[l])‖ ≤ ‖(m : ℚ_[l])‖ ∧ ‖(m.choose 2 : ℚ_[l])‖ ≤ ‖(m : ℚ_[l])‖ := by
    by_cases c : m = l
    · subst c
      obtain ⟨k, hk⟩ := hm.dvd_choose_self two_ne_zero h2
      rw [hk, Nat.cast_mul, norm_mul]
      exact ⟨le_rfl, mul_le_of_le_one_right m0.le (IsUltrametricDist.norm_natCast_le_one _ k)⟩
    · rw [Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hl.out hm).2 (Ne.symm c))]
      exact ⟨r1.le, IsUltrametricDist.norm_natCast_le_one _ _⟩
  have := (rulesImpl.add (r := ‖(m : ℚ_[l])‖ * ‖(l : ℚ_[l])‖) (fun i j => ((aMemIntermediateField h (norm_nonneg _) r1.le m).2 i j).trans
    (mul_le_mul_of_nonneg_right a (norm_nonneg _))) fun i j => (h.smul (m.choose 2 : ℚ_[l]) i j).trans
      (mul_le_mul_of_nonneg_right b (norm_nonneg _))).inlIdentity (by positivity) v
  rw [sub_add_cancel, sub_mulVec, e, zero_sub, norm_neg, smul_mulVec, one_mulVec, norm_smul, mul_assoc,
    mul_le_mul_iff_right₀ m0] at this
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v])
theorem powEqU_2 (h2 : 2 < l) {m : ℕ} (h0 : 0 < m) : ∀ {γ : FlipCondition n ℚ_[l]}, rulesImpl ‖(l : ℚ_[l])‖ (γ - 1) → ∀ {v}, γ ^ m *ᵥ v = v → γ *ᵥ v = v := by
  induction m using induction_on_primes with
  | zero => omega
  | one => exact fun _ _ e => by rwa [pow_one] at e
  | prime_mul q m hq ih =>
    refine fun {γ} h v e => ih (Nat.pos_of_mul_pos_left h0) h (sub_eq_zero.1 (vEqZero_30 h2
      (h.mulIdentityLetI (norm_nonneg _) Padic.norm_p_lt_one.le m) hq ?_))
    rw [show γ ^ m *ᵥ v - v = (γ ^ m - 1) *ᵥ v by rw [sub_mulVec, one_mulVec], mulVec_mulVec, geom_sum_mul, ← pow_mul, mul_comm m,
      sub_mulVec, e, one_mulVec, sub_self]
theorem degreeEqPow (U : CoeffConstantZeroCondition n) {a : MatrixMvPolynomialCondition n ℚ_[l]} (h : a ∈ filterInProof_6 ℚ_[l] U) : ∃ N : ℕ, 0 < N ∧ ∀ ε > 0, ∃ b : MatrixMvPolynomialCondition n ℤ, zeroLocusGt b ∈ U ∧
    ‖(N : ℚ_[l]) • a - polynomialInProof_5 ℚ_[l] (zeroLocusGt b)‖ ≤ ε := by
  have logDetEqMax : ∀ (k : ℤ) (b : MatrixMvPolynomialCondition n ℤ), zeroLocusGt (k • b) = (k : ℚ) • zeroLocusGt b ∧ polynomialInProof_5 ℚ_[l] (zeroLocusGt (k • b)) = (k : ℚ_[l]) • polynomialInProof_5 ℚ_[l] (zeroLocusGt b) := fun k b =>
    ⟨funext fun i => by simp [zeroLocusGt], funext fun i => by simp [zeroLocusGt, polynomialInProof_5]⟩
  have n1 : ∀ (c : ℚ_[l]) (v : MatrixMvPolynomialCondition n ℚ_[l]) ε, ‖c‖ ≤ 1 → ‖v‖ ≤ ε → ‖c • v‖ ≤ ε := fun c v ε a b =>
    (norm_smul c v).trans_le ((mul_le_of_le_one_left (norm_nonneg _) a).trans b)
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨d, A, -, d0, e, -⟩ := AdelicGaloisAction.existsElimInl x x
    refine ⟨d, d0, fun ε h => ⟨A, e ▸ U.smul_mem _ hx, (norm_eq_zero.2 (sub_eq_zero.2 (funext fun i => ?_))).trans_le h.le⟩⟩
    simp [e, polynomialInProof_5]
  | zero => exact ⟨1, one_pos, fun ε h => ⟨0, AdelicGaloisAction.aevalIff_16 ▸ U.zero_mem, (norm_eq_zero.2 (funext fun i => by simp [polynomialInProof_5, zeroLocusGt])).trans_le h.le⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, a, b⟩ := hx
    obtain ⟨N', a', b'⟩ := hy
    refine ⟨N * N', Nat.mul_pos a a', fun ε h => ?_⟩
    obtain ⟨z, c, d⟩ := b ε h
    obtain ⟨z', c', d'⟩ := b' ε h
    refine ⟨(N' : ℤ) • z + (N : ℤ) • z', ?_, le_of_eq_of_le (congrArg norm (funext fun i => ?_))
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (n1 N' _ ε (IsUltrametricDist.norm_natCast_le_one _ _) d)
        (n1 N _ ε (IsUltrametricDist.norm_natCast_le_one _ _) d')))⟩
    · convert U.add_mem (U.smul_mem N' c) (U.smul_mem N c') using 1
      exact funext fun i => by simp [zeroLocusGt]
    · simp [zeroLocusGt, polynomialInProof_5]
      ring
  | smul c x _ hx =>
    obtain ⟨N, a, b⟩ := hx
    obtain ⟨m, hm⟩ := small l ‖c‖
    rw [← norm_mul] at hm
    refine ⟨l ^ m * N, Nat.mul_pos (pow_pos hl.out.pos m) a, fun ε h => ?_⟩
    obtain ⟨z, c', d⟩ := b ε h
    obtain ⟨k, hk⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨_, hm⟩ : ℤ_[l]) h
    refine ⟨k • z, (logDetEqMax k z).1 ▸ U.smul_mem _ c', le_of_eq_of_le (congrArg norm ?_) ((IsUltrametricDist.norm_add_le_max _
      ((((l ^ m : ℕ) : ℚ_[l]) * c - k) • polynomialInProof_5 ℚ_[l] (zeroLocusGt z))).trans (max_le (n1 _ _ ε hm d) ((norm_smul _ _).trans_le
        ((mul_le_of_le_one_right (norm_nonneg _) ((pi_norm_le_iff_of_nonneg one_pos.le).2 fun i => ?_)).trans
          ((dist_eq_norm _ _).symm.trans_le hk.le)))))⟩
    · rw [(logDetEqMax k z).2, Nat.cast_mul]
      module
    · simpa [polynomialInProof_5, zeroLocusGt] using IsUltrametricDist.norm_intCast_le_one ℚ_[l] (z i)
theorem rootsIffNatDegree {b : MatrixMvPolynomialCondition n ℤ} {j : ℕ} : (∀ i, (l : ℤ) ^ j ∣ b i) ↔ ‖polynomialInProof_5 ℚ_[l] (zeroLocusGt b)‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by
  rw [pi_norm_le_iff_of_nonneg (by positivity), Padic.norm_p, inv_pow, ← _root_.zpow_natCast, ← _root_.zpow_neg]
  exact forall_congr' fun i => by simpa [polynomialInProof_5, zeroLocusGt] using (Padic.norm_int_le_pow_iff_dvd (b i) j).symm
theorem mvPolynomialEqZero_3 {v : MatrixMvPolynomialCondition n ℚ_[l]} {r : ℝ} (h : ∀ j : ℕ, ‖v‖ ≤ r * ‖(l : ℚ_[l])‖ ^ j) : v = 0 := norm_le_zero_iff.1
  (ge_of_tendsto' (mul_zero r ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one).const_mul r) h)
theorem rulesInProof_10 (Lt : LieLattice n) (x : MatrixMvPolynomialCondition n ℚ_[l]) : rulesImpl ‖x‖ (ad Lt _ x) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => (norm_mul _ _).trans_le
    ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (norm_le_pi_norm x k))
end
section
variable {n : ℕ} {F : Type} [Field F] [CharZero F] {Lt : LieLattice n}
theorem subIdentity_46 {R S : Type} [Ring R] [Ring S] (f : R →+* S) (x : R) : f x - 1 = f (x - 1) := by rw [map_sub, map_one]
theorem castEqPolynomial (α : FlipCondition n ℚ) (x : MatrixMvPolynomialCondition n ℚ) : α.map Rat.cast *ᵥ polynomialInProof_5 F x = polynomialInProof_5 F (α *ᵥ x) :=
  funext fun i => (RingHom.map_mulVec (Rat.castHom F) α x i).symm
theorem polynomialEqCast (t : MatrixMvPolynomialCondition n ℚ) : ad Lt F (polynomialInProof_5 F t) = (ad Lt ℚ t).map Rat.cast := Matrix.ext fun i j => by
  simp [ad, polynomialInProof_5, Matrix.sum_apply]
theorem xEqY_24 {x y : MatrixMvPolynomialCondition n ℚ} (h : polynomialInProof_5 F x = polynomialInProof_5 F y) : x = y := funext fun i => Rat.cast_injective (congrFun h i)
theorem polynomialEqZero_3 : polynomialInProof_5 F (0 : MatrixMvPolynomialCondition n ℚ) = 0 := funext fun _ => Rat.cast_zero
theorem polynomialMemFilter {U : CoeffConstantZeroCondition n} {x : MatrixMvPolynomialCondition n ℚ} (h : x ∈ U) : polynomialInProof_5 F x ∈ filterInProof_6 F U := Submodule.subset_span ⟨x, h, rfl⟩
theorem algebraMapIdentity_35 (φ : F →ₗ[ℚ] ℚ) (α : FlipCondition n ℚ) (y : MatrixMvPolynomialCondition n F) : α *ᵥ (φ ∘ y) = φ ∘ (α.map Rat.cast *ᵥ y) := funext fun i => by
  simp [mulVec, dotProduct, ← Rat.smul_def]
theorem wMembership_7 {U : CoeffConstantZeroCondition n} {W : Submodule F (MatrixMvPolynomialCondition n F)} (A : FlipCondition n F) (h : ∀ x ∈ U, A *ᵥ polynomialInProof_5 F x ∈ W) : ∀ x ∈ filterInProof_6 F U, A *ᵥ x ∈ W :=
  (Submodule.span_le (p := W.comap A.mulVecLin)).2 (by rintro _ ⟨x, a, rfl⟩; exact h x a)
theorem castEqZero_2 {α β : FlipCondition n ℚ} (h : ∀ x, α *ᵥ x = 0 → β *ᵥ x = 0) {y : MatrixMvPolynomialCondition n F} (e : α.map Rat.cast *ᵥ y = 0) :
    β.map Rat.cast *ᵥ y = 0 := wMembership_7 (W := ⊥) (U := LinearMap.ker α.mulVecLin) _
  (fun x a => show _ = 0 by rw [castEqPolynomial, h x a, polynomialEqZero_3]) y (submoduleIff_3.2 fun φ => show α *ᵥ _ = 0 by
    rw [algebraMapIdentity_35, e]; exact funext fun _ => map_zero φ)
omit [CharZero F] in
theorem vMembership_7 {A B : FlipCondition n F} {W : Submodule F (MatrixMvPolynomialCondition n F)} (h : ∀ x ∈ W, A *ᵥ x ∈ W) (b : B ∈ Algebra.adjoin F {A}) :
    ∀ x ∈ W, B *ᵥ x ∈ W := by
  induction b using Algebra.adjoin_induction with
  | mem z hz => exact Set.mem_singleton_iff.1 hz ▸ h
  | algebraMap r => exact fun x a => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact W.smul_mem r a
  | add x y _ _ hx hy => exact fun z a => add_mulVec x y z ▸ W.add_mem (hx z a) (hy z a)
  | mul x y _ _ hx hy => exact fun z a => mulVec_mulVec z x y ▸ hx _ (hy z a)
omit [CharZero F] in
theorem submoduleMatrixPos {A : FlipCondition n F} {v : MatrixMvPolynomialCondition n F} (h : A *ᵥ v = v) (k : ℕ) : A ^ k *ᵥ v = v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, ih]
omit [CharZero F] in
theorem vIdentity_34 {A B : FlipCondition n F} (c : Commute A B) (h1 : ∀ k, 0 < k → ∀ v, B ^ k *ᵥ v = v → (B - 1) *ᵥ v = 0)
    (h2 : ∀ v, (B - 1) *ᵥ (B - 1) *ᵥ v = 0 → (B - 1) *ᵥ v = 0) :
    ∃ i ≤ n, ∀ k, 0 < k → ∀ v, (A * B ^ i) ^ k *ᵥ v = v → B *ᵥ v = v := by
  by_contra! h
  choose! k mvPolynomialInProof v v1 v2 using h
  obtain ⟨K, K0, hK⟩ : ∃ K, 0 < K ∧ ∀ i ≤ n, k i ∣ K := ⟨∏ i ∈ Finset.range (n + 1), k i,
    Finset.prod_pos fun i a => mvPolynomialInProof i (Finset.mem_range_succ_iff.1 a), fun i a => Finset.dvd_prod_of_mem _ (Finset.mem_range_succ_iff.2 a)⟩
  let T := fun i => (A * B ^ i) ^ K
  have c1 : ∀ i, Commute B (T i) := fun i => (c.symm.mul_right ((Commute.refl B).pow_right i)).pow_right K
  have c2 : ∀ i j, Commute (T i) (T j) := fun i j => ((((Commute.refl A).mul_right (c.pow_right j)).pow_right K).mul_left
    ((c1 j).pow_left i)).pow_left K
  have equivPerm : ∀ {X Y : FlipCondition n F}, Commute X Y → ∀ v, X *ᵥ Y *ᵥ v = Y *ᵥ X *ᵥ v := fun c v => by rw [mulVec_mulVec, c.eq, mulVec_mulVec]
  have c3Impl : ∀ i, Commute (B - 1) (T i) := fun i => (c1 i).sub_left (.one_left _)
  have key : ∀ (s : Finset (Fin (n + 1))) (w : Fin (n + 1) → MatrixMvPolynomialCondition n F), (∀ i : Fin (n + 1), T i *ᵥ w i = w i ∨ i.1 ∉ s.image Fin.val) →
      ∑ i ∈ s, (B - 1) *ᵥ w i = 0 → ∀ i ∈ s, (B - 1) *ᵥ w i = 0 := fun s => by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert j s lt ih =>
      intro w f z
      have f' : ∀ i ∈ insert j s, T i *ᵥ w i = w i := fun i a => (f i).resolve_right (not_not.2 (Finset.mem_image_of_mem _ a))
      have matrixCons : j ∉ s := fun a => (lt j a).false
      rw [Finset.sum_insert matrixCons] at z
      have t : ∀ i ∈ s, (B - 1) *ᵥ w i = 0 := fun i a => by
        have := ih (fun i => T j *ᵥ w i - w i) (fun i => or_iff_not_imp_right.2 fun b => by
          obtain ⟨i', b, e⟩ := Finset.mem_image.1 (not_not.1 b)
          rw [mulVec_sub, equivPerm (c2 i j), f' i (Finset.mem_insert_of_mem (Fin.ext e ▸ b))]) (by
          simp only [mulVec_sub, equivPerm (c3Impl j), Finset.sum_sub_distrib, ← mulVec_sum, eq_neg_of_add_eq_zero_right z]
          rw [mulVec_neg, ← equivPerm (c3Impl j), f' j (Finset.mem_insert_self _ _), sub_self]) i a
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (show i.1 < j.1 from lt i a)
        refine h2 _ (h1 ((d + 1) * K) (by positivity) _ ?_)
        rw [mulVec_sub, sub_eq_zero, show T j = B ^ ((d + 1) * K) * T i by
          rw [← (c1 i).pow_left _ |>.symm.eq, pow_mul, ← ((c.pow_right _).mul_left ((Commute.refl B).pow_pow _ _)).mul_pow,
            Matrix.mul_assoc, ← pow_add, ← add_assoc, ← hd], ← mulVec_mulVec, f' i (Finset.mem_insert_of_mem a)] at this
        rw [equivPerm (((Commute.refl B).sub_right (.one_right B)).pow_left _), this]
      rw [Finset.sum_eq_zero t, add_zero] at z
      exact Finset.forall_mem_insert _ _ _ |>.2 ⟨z, t⟩
  have li : LinearIndependent F fun i : Fin (n + 1) => (B - 1) *ᵥ v i := linearIndependent_iff'.2 fun s g z i a => by
    have := key s (fun i => g i • v i) (fun i => .inl (by
      obtain ⟨r, hr⟩ := hK i i.is_le
      simp only [T]
      rw [mulVec_smul, hr, pow_mul, submoduleMatrixPos (v1 i i.is_le)])) (by simpa only [mulVec_smul] using z) i a
    rw [mulVec_smul, sub_mulVec, one_mulVec] at this
    exact (smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (v2 i i.is_le))
  simpa using li.fintype_card_le_finrank
end
section
variable {p n : ℕ} [hp : Fact p.Prime] {u : ℕ → FlipCondition n ℤ} {γ : FlipCondition n (expAevalIdentity p)}
omit hp in
theorem evalIdentityIdentity_26 (q : primesSubringMonomial p) (a : FlipCondition n (expAevalIdentity p)) (v : MatrixMvPolynomialCondition n (expAevalIdentity p)) : (fun i => (a *ᵥ v) i q) = evalIdentity_26 q a *ᵥ fun i => v i q :=
  funext (RingHom.map_mulVec (Pi.evalRingHom (fun q : primesSubringMonomial p => ℚ_[q.1.1]) q) a v)
omit hp in
theorem aevalIff_17 {a : FlipCondition n (expAevalIdentity p)} {x y : MatrixMvPolynomialCondition n ℚ} : a *ᵥ isAdicCompleteIdeal_2 p x = isAdicCompleteIdeal_2 p y ↔ ∀ q, evalIdentity_26 q a *ᵥ polynomialInProof_5 _ x = polynomialInProof_5 _ y :=
  ⟨fun h q => (evalIdentityIdentity_26 q a _).symm.trans (by rw [h]), fun h => funext fun i => funext fun q =>
    (congrFun (evalIdentityIdentity_26 q a (isAdicCompleteIdeal_2 p x)) i).trans (congrFun (h q) i)⟩
theorem polynomialLeNorm (lieSubalgebraLieSpan : subfieldInProof_3 u γ) (q : primesSubringMonomial p) (j : ℕ) (a : MatrixMvPolynomialCondition n ℤ) :
    ‖polynomialInProof_5 ℚ_[q.1.1] (zeroLocusGt (u (q.1.1 ^ j) *ᵥ a)) - evalIdentity_26 q γ *ᵥ polynomialInProof_5 _ (zeroLocusGt a)‖ ≤ ‖(q.1.1 : ℚ_[q.1.1])‖ ^ j := by
  have := (rulesIff.1 (normIff_2.1 (lieSubalgebraLieSpan _ (pow_pos q.1.2.pos j) (K.isRelPrimeBind hp.out q j)) q)).inlIdentity (norm_nonneg _) (polynomialInProof_5 _ (zeroLocusGt a))
  rw [map_sub, sub_mulVec, Nat.cast_pow, norm_pow] at this
  rw [AdelicGaloisAction.castInProof, ← castEqPolynomial]
  exact this.trans (mul_le_of_le_one_right (by positivity) (by simpa using (rootsIffNatDegree (l := q.1.1) (b := a) (j := 0)).1 (by simp)))
omit hp in
theorem polynomialIdentity_161 {F : Type} [Field F] [CharZero F] (a b : MatrixMvPolynomialCondition n ℤ) : polynomialInProof_5 F (zeroLocusGt (a - b)) = polynomialInProof_5 F (zeroLocusGt a) - polynomialInProof_5 F (zeroLocusGt b) :=
  funext fun i => by simp [polynomialInProof_5, zeroLocusGt]
theorem evalIdentityMemFilter {U : CoeffConstantZeroCondition n} (c : SupportMonomialCondition u U U) (lieSubalgebraLieSpan : subfieldInProof_3 u γ) (q : primesSubringMonomial p) : ∀ x ∈ filterInProof_6 _ U, evalIdentity_26 q γ *ᵥ x ∈ filterInProof_6 _ U :=
  wMembership_7 _ fun x hx => by
    obtain ⟨d, A, -, d0, e, -⟩ := AdelicGaloisAction.existsElimInl x x
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℚ_[q.1.1]) ≠ 0), ← mulVec_smul,
      show (d : ℚ_[q.1.1]) • polynomialInProof_5 _ x = polynomialInProof_5 _ (zeroLocusGt A) from funext fun i => by simp [e, polynomialInProof_5]]
    refine (filterInProof_6 ℚ_[q.1.1] U).closed_of_finiteDimensional.closure_subset (Metric.mem_closure_iff.2 fun ε h => ?_)
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one h (Padic.norm_p_lt_one (p := q.1.1))
    obtain ⟨b, b1Impl, b2Impl⟩ := c _ (pow_pos q.1.2.pos j) A (e ▸ U.smul_mem _ hx)
    have := rootsIffNatDegree.1 fun i => Nat.cast_pow (α := ℤ) q.1.1 j ▸ b2Impl i
    rw [polynomialIdentity_161, ← dist_eq_norm] at this
    exact ⟨_, polynomialMemFilter b1Impl, ((IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le
      ((dist_eq_norm' _ _).trans_le (polynomialLeNorm lieSubalgebraLieSpan q j A)) this)).trans_lt hj⟩
theorem expSymIffSubring (lieSubalgebraLieSpan : subfieldInProof_3 u γ) (q : primesSubringMonomial p) (h : expSym q.1.1 (u q.1.1) 1) : rulesImpl ‖(q.1.1 : ℚ_[q.1.1])‖ (evalIdentity_26 q γ - 1) := by
  choose k hk using h
  have := (normIff_2.1 (lieSubalgebraLieSpan _ q.1.2.pos (pow_one q.1.1 ▸ K.isRelPrimeBind hp.out q 1)) q).symm.trans (normIff_2.1 (matrixInProof_124 hp.out (β := 1)
    ⟨0, .of k, Matrix.ext fun i j => by
      simpa [SubgroupZModCondition.isAlgebraicIff, Matrix.one_apply] using congrArg (Int.cast : ℤ → ℚ) (hk i j)⟩) q)
  rwa [rulesIff, matrixIdentity_22, map_sub, map_one] at this
end
theorem polynomialEvalIdentity {D : Dt} {p : ℕ} [Fact p.Prime] {u γ t} (q : primesSubringMonomial p) (lieSubalgebraLieSpan : subfieldInProof_3 u γ) (coeffIffRange : MulFinTwoEtaFinTwoTheory.CoeffEvalCondition (D := D) q.1.1 u t) {a b}
    (a1 : ad D.L _ (polynomialInProof_5 _ (zeroLocusGt t)) *ᵥ a = 0) (b1Impl : ad D.L _ (polynomialInProof_5 _ (zeroLocusGt t)) *ᵥ b = 0) (a2 : evalIdentity_26 q γ *ᵥ a = a) (b2Impl : evalIdentity_26 q γ *ᵥ b = b) :
    ad D.L _ a *ᵥ b = 0 := by
  obtain ⟨m, coeffIffRange⟩ := coeffIffRange
  have az : ∀ x : MatrixMvPolynomialCondition D.n ℤ, AdelicGaloisAction.isAlgebraicIff (ad D.L ℤ x) = ad D.L ℚ (zeroLocusGt x) := fun x => Matrix.ext fun i j => by
    simp [ad, zeroLocusGt, Matrix.sum_apply, -zsmul_eq_mul]
  have tendstoGtAtTop : 0 < ‖(q.1.1 : ℚ_[q.1.1])‖ := K.valuePos_20 q q.1.2.pos
  have k : ∀ {a}, ad D.L _ (polynomialInProof_5 _ (zeroLocusGt t)) *ᵥ a = 0 → evalIdentity_26 q γ *ᵥ a = a → ∃ N : ℚ_[q.1.1], N ≠ 0 ∧ ∀ j : ℕ, ∃ x, ad D.L ℤ t *ᵥ x = 0 ∧
      (∀ i, (q.1.1 : ℤ) ^ j ∣ (u (q.1.1 ^ j) *ᵥ x - x) i) ∧ ‖N • a - polynomialInProof_5 _ (zeroLocusGt x)‖ ≤ ‖(q.1.1 : ℚ_[q.1.1])‖ ^ j := fun {a} a1 a2 => by
    obtain ⟨N, inlInr_2, h⟩ := degreeEqPow (LinearMap.ker (ad D.L ℚ (zeroLocusGt t)).mulVecLin) (a := a) (submoduleIff_3.2 fun φ => by
      rw [LinearMap.mem_ker, mulVecLin_apply, algebraMapIdentity_35, ← polynomialEqCast, a1]; exact funext fun _ => map_zero φ)
    refine ⟨N, Nat.cast_ne_zero.2 inlInr_2.ne', fun j => (h _ (pow_pos tendstoGtAtTop j)).imp fun x h => ⟨AdelicGaloisAction.injectiveMatrix (by
      rw [AdelicGaloisAction.castInProof, az, AdelicGaloisAction.aevalIff_16]; exact h.1), rootsIffNatDegree.2 ?_, h.2⟩⟩
    have := ((rulesIff.1 (lieSubalgebraLieSpan.int (q := q))).inlIdentity one_pos.le _).trans ((one_mul _).trans_le h.2)
    rw [mulVec_sub, mulVec_smul, a2] at this
    rw [polynomialIdentity_161, ← dist_eq_norm]
    exact (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le ((dist_eq_norm _ _).trans_le (polynomialLeNorm lieSubalgebraLieSpan q j x))
      ((IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le ((dist_eq_norm' _ _).trans_le this) ((dist_eq_norm _ _).trans_le h.2))))
  obtain ⟨N, inlInr_2, ha⟩ := k a1 a2
  obtain ⟨N', submoduleMatrix, hb⟩ := k b1Impl b2Impl
  refine (smul_eq_zero_iff_right (mul_ne_zero inlInr_2 submoduleMatrix)).1 (mvPolynomialEqZero_3 (r := ‖N' • b‖ + 2) fun j => ?_)
  obtain ⟨x, x1, x2Impl, powBoundInProof_2⟩ := ha (j + m)
  obtain ⟨y, y1Impl, y2, hRLeY⟩ := hb (j + m)
  have le := pow_le_pow_of_le_one tendstoGtAtTop.le (normLeHouse q _) (Nat.le_add_right j m)
  have h1 := rootsIffNatDegree.1 (coeffIffRange x y j x1 y1Impl fun i => ⟨x2Impl i, y2 i⟩)
  rw [AdelicGaloisAction.castInProof, az, ← castEqPolynomial, ← polynomialEqCast] at h1
  have h2 := ((rulesInProof_10 D.L _).inlIdentity (norm_nonneg _) (N' • b)).trans (mul_le_mul_of_nonneg_right (powBoundInProof_2.trans le) (norm_nonneg _))
  have h3 := ((rulesInProof_10 D.L (polynomialInProof_5 _ (zeroLocusGt x))).inlIdentity (norm_nonneg _) _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (by simpa using (rootsIffNatDegree (l := q.1.1) (b := x) (j := 0)).1 (by simp))).trans (hRLeY.trans le))
  refine (le_of_eq_of_le (congrArg norm ?_) norm_add₃_le).trans ((add_le_add_three h2 h3 h1).trans_eq (by ring))
  rw [subIdentity, matrixMapSmulEq, sub_mulVec, mulVec_sub, smul_mulVec, mulVec_smul _ N', smul_smul]
  abel
theorem subgroupZModSubmodule_5 (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (submoduleInProof_36 : AdelicGaloisAction.ValuationPrimesExpSymCondition) (matrixInProof_26 : CoreConditionSpanInsertCondition) : LieCondition_2 := by
  intro D C σ y u U m a
  obtain ⟨u', w, -⟩ := (AdelicGaloisAction.matrixEqZero_4 D (AdelicGaloisAction.linExpSym C) σ y y u m).1
  have o := submoduleSpanInduction a
  obtain ⟨V, l, t, e⟩ := (dimInProof_2 D U y).1 o
  have q : submoduleInProof_2 V ⊓ D.pp y = submoduleInProof_2 U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (submoduleIff_2.2 l)) (by
    rw [finrankEqMinpolyIdentity o, finrankEqMinpolyIdentity t.1]; exact Nat.mul_le_mul_left 2 ((dimInProof_3 D U y o).2.1 V t.1 e.ge).1)
  obtain ⟨H, h⟩ : ∃ H : CoeffConstantZeroCondition D.n, ∀ z, z ∈ H ↔ ad D.L ℝ y *ᵥ isAdicCompleteIdeal z = 0 :=
    ⟨LinearMap.ker ((ad D.L ℝ y).mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _), fun _ => Iff.rfl⟩
  have s : U = V ⊔ U ⊓ H := le_antisymm (fun z k => by
    obtain ⟨b, b1Impl, b2Impl⟩ := subEqZero_6 V (fun _ a k => funext fun j => Rat.cast_eq_zero.1
      (congrFun (wEqZero_2 t.1 _ (submoduleMembership a) (valueEqZero_60 k)) j)) z
    have c := sub_mem k (l b1Impl)
    exact Submodule.mem_sup.2 ⟨b, b1Impl, z - b, ⟨c, (h _).2 (wEqZero_2 t.1 _ (q.ge ⟨o.2.2 _ c, _, rfl⟩).1 fun x r => by
      rw [vecMulTransposeDotProductMulVecEq, valueEqZero_60 b2Impl _ (wMembership t.1.2.2 x r), neg_zero])⟩, add_sub_cancel _ _⟩) (sup_le l inf_le_left)
  exact (congrArg₂ (SupportMonomialCondition u) s s).mpr ((AdelicGaloisAction.k D u u' w _ _ (submoduleInProof_36 D _ σ y u V m t)).2.1 (U ⊓ H) (U ⊓ H)
    fun N p a k => ⟨a, k, fun i => matrixInProof_26 D _ σ y u m a ((h _).1 k.2) N i p⟩).2


end PureShimura.PadicFrobenius
