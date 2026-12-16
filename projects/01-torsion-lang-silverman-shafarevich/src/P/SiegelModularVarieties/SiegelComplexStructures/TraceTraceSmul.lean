import P.SiegelModularVarieties.ProductLieSubalgebras.TraceDiagApply

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.MapTraceTraceTheory
open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

structure PrImpl (H : Submodule ℝ (Matrix n n ℝ)) (N : ℝ) (e : Matrix (n × n) (n × n) ℝ) : Prop where
  mem : ∀ x, matrixInProof_44 e x ∈ H
  id : ∀ x ∈ H, matrixInProof_44 e x = N • x
  sym : ∀ x y, (matrixInProof_44 e x * y).trace = (x * matrixInProof_44 e y).trace

theorem aLeC {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ^ 2 ≤ c * a) : a ≤ c := by
  rcases ha.lt_or_eq with h0 | h0
  · exact le_of_mul_le_mul_right (by rwa [← sq]) h0
  · rwa [← h0]

variable {st : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ} {b : n × n → Matrix n n ℝ}

theorem IsAlgebraicInlIdentityCondition.proj (I : IsAlgebraicInlIdentityCondition st b) {H : Submodule ℝ (Matrix n n ℝ)} {N : ℝ} {e : Matrix (n × n) (n × n) ℝ}
    (he : PrImpl H N e) (hst : ∀ x ∈ H, st x ∈ H) (x : Matrix n n ℝ) :
    (matrixInProof_44 e x * st (matrixInProof_44 e x)).trace ≤ N ^ 2 * (x * st x).trace := by
  refine aLeC (I.nn _) (mul_nonneg (sq_nonneg _) (I.nn _)) ?_
  have h1 : (matrixInProof_44 e x * st (matrixInProof_44 e x)).trace = N * (x * st (matrixInProof_44 e x)).trace := by
    rw [he.sym, he.id _ (hst _ (he.mem x)), Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  conv_lhs => rw [h1]
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (I.cs _ _) (sq_nonneg _)

theorem IsAlgebraicInlIdentityCondition.colIdentity (I : IsAlgebraicInlIdentityCondition st b) (a x : Matrix n n ℝ) :
    ((a * x - x * a) * st (a * x - x * a)).trace ≤ 4 * (a * st a).trace * (x * st x).trace := by
  have h1 := I.sub a x
  have h2 := I.sub x a
  have h3 := I.nn (a * x + x * a)
  generalize a * x = u at *
  generalize x * a = w at *
  simp only [map_sub, map_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.trace_sub,
    Matrix.trace_add] at *
  linarith

theorem IsAlgebraicInlIdentityCondition.evalIffAeval (a c : ℝ) (x y : Matrix n n ℝ) :
    ((a • x - c • y) * st (a • x - c • y)).trace + ((c • x + a • y) * st (c • x + a • y)).trace =
      (a ^ 2 + c ^ 2) * ((x * st x).trace + (y * st y).trace) := by
  simp only [map_sub, map_add, map_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.trace_sub, Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem IsAlgebraicInlIdentityCondition.traceLeCard_6 (I : IsAlgebraicInlIdentityCondition st b) {M : Submodule ℝ (Matrix n n ℝ)} {p : Matrix (n × n) (n × n) ℝ}
    (hp : PrImpl M 1 p) (hst : ∀ x ∈ M, st x ∈ M) (x y : Matrix n n ℝ) :
    (ad x * ad y * p).trace ^ 2 ≤
      (4 * Fintype.card (n × n)) ^ 2 * ((x * st x).trace * (y * st y).trace) := by
  rw [I.tr]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  have h : ∀ q : n × n, (matrixInProof_44 (ad x * ad y * p) (b q) * st (b q)).trace ^ 2 ≤
      16 * ((x * st x).trace * (y * st y).trace) := by
    intro q
    refine (I.cs _ _).trans ?_
    rw [I.one, mul_one, matrixIdentity_152, matrixIdentity_152, matrixEqMul_57, matrixEqMul_57]
    have h1 := I.proj hp hst (b q)
    rw [I.one] at h1
    have h2 := I.colIdentity y (matrixInProof_44 p (b q))
    have h3 := I.nn x
    have h4 := I.nn y
    refine (I.colIdentity _ _).trans ?_
    have h5 : ((y * matrixInProof_44 p (b q) - matrixInProof_44 p (b q) * y) * st (y * matrixInProof_44 p (b q) - matrixInProof_44 p (b q) * y)).trace ≤
      4 * (y * st y).trace := h2.trans (by nlinarith)
    nlinarith
  have h' := Finset.sum_le_card_nsmul Finset.univ _ _ fun q _ => h q
  rw [nsmul_eq_mul, Finset.card_univ] at h'
  rw [Finset.card_univ]
  refine (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  ring

theorem IsAlgebraicInlIdentityCondition.xEqZero_70 (I : IsAlgebraicInlIdentityCondition st b) {M : Submodule ℝ (Matrix n n ℝ)} {p : Matrix (n × n) (n × n) ℝ}
    (hp : PrImpl M 1 p) (hst : ∀ x ∈ M, st x ∈ M) (hbrImpl : ∀ a ∈ M, ∀ z ∈ M, a * z - z * a ∈ M)
    (perfectFieldIsLocalRing : ∀ y : Matrix n n ℝ, (∀ z ∈ M, ∀ z' ∈ M, (y * (z * z' - z' * z)).trace = 0) →
      ∀ w ∈ M, (y * w).trace = 0)
    (x : Matrix n n ℝ) (hx : x ∈ M) (h : (ad x * ad (st x) * p).trace = 0) : x = 0 := by
  have h1 : ∀ y, (matrixInProof_44 (ad x * ad (st x) * p) y * st y).trace =
      (matrixInProof_44 (ad (st x) * p) y * st (matrixInProof_44 (ad (st x) * p) y)).trace := by
    intro y
    rw [matrixIdentity_152, matrixIdentity_152, matrixIdentity_152, matrixEqMul_57, matrixEqMul_57]
    have hz := hp.mem y
    have hw := hbrImpl x hx _ (hbrImpl _ (hst x hx) _ hz)
    have e1 : ∀ w ∈ M, (w * st y).trace = (w * st (matrixInProof_44 p y)).trace := by
      intro w hw
      rw [I.sym w y, I.sym w (matrixInProof_44 p y), hp.sym, hp.id _ (hst w hw), one_smul]
    rw [e1 _ hw]
    generalize matrixInProof_44 p y = z
    rw [map_sub, I.mul, I.mul, I.inv]
    generalize st x * z - z * st x = u
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm x (u * st z), Matrix.mul_assoc]
  rw [I.tr] at h
  simp only [h1] at h
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => I.nn _] at h
  have h2 : ad (st x) * p = 0 := I.span _ fun q => I.detEqZero _ (h q (Finset.mem_univ _))
  refine I.detEqZero x ?_
  rw [Matrix.trace_mul_comm]
  refine perfectFieldIsLocalRing _ (fun z hz z' _ => ?_) x hx
  have h3 : st x * z - z * st x = 0 := by
    have := matrixEqZero_19 z
    rwa [← h2, matrixIdentity_152, hp.id z hz, one_smul, matrixEqMul_57] at this
  rw [← traceIdentity_20, h3, Matrix.zero_mul, Matrix.trace_zero]

theorem IsAlgebraicInlIdentityCondition.sMemEval (I : IsAlgebraicInlIdentityCondition st b) {H M : Submodule ℝ (Matrix n n ℝ)} {N : ℝ} (hN : N ≠ 0)
    {e p T : Matrix (n × n) (n × n) ℝ} (he : PrImpl H N e) (hp : PrImpl M 1 p)
    (hH : ∀ x ∈ H, st x ∈ H) (hM : ∀ x ∈ M, st x ∈ M) (hle : M ≤ H)
    (hbrImpl : ∀ a ∈ H, ∀ z ∈ M, a * z - z * a ∈ M)
    (perfectFieldIsLocalRing : ∀ y : Matrix n n ℝ, (∀ z ∈ M, ∀ z' ∈ M, (y * (z * z' - z' * z)).trace = 0) →
      ∀ w ∈ M, (y * w).trace = 0)
    (hT : ∀ r q, T r q = (ad (matrixInProof_44 e (single q.1 q.2 1)) * ad (matrixInProof_44 e (single r.2 r.1 1)) * p).trace) :
    (∀ x, matrixInProof_44 T x ∈ M) ∧ (∀ x, matrixInProof_44 T (x - matrixInProof_44 p x) = 0) ∧ (∀ x ∈ M, matrixInProof_44 T x = 0 → x = 0) ∧
      ∀ x, (matrixInProof_44 T x * st (matrixInProof_44 T x)).trace ≤ (4 * Fintype.card (n × n) * N ^ 2) ^ 2 * (x * st x).trace := by
  have hK : ∀ x y, (matrixInProof_44 T x * y).trace = (ad (matrixInProof_44 e x) * ad (matrixInProof_44 e y) * p).trace :=
    matrixIdentity_788 (LinearMap.mk₂ ℝ (fun x y => (ad (matrixInProof_44 e x) * ad (matrixInProof_44 e y) * p).trace)
      (fun _ _ _ => by simp only [map_add, addIdentity_2, Matrix.add_mul, Matrix.trace_add])
      (fun _ _ _ => by simp only [map_smul, matrixMapSmulEq, Matrix.smul_mul, Matrix.trace_smul])
      (fun _ _ _ => by simp only [map_add, addIdentity_2, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add])
      (fun _ _ _ => by simp only [map_smul, matrixMapSmulEq, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul]))
      T hT
  have hc : ∀ x, ∀ z ∈ M, matrixInProof_44 e (x - matrixInProof_44 p x) * z - z * matrixInProof_44 e (x - matrixInProof_44 p x) = 0 := by
    intro x z hz
    refine I.detEqZero _ ?_
    have h1 := hbrImpl _ (hle hz) _ (hM _ (hbrImpl _ (he.mem (x - matrixInProof_44 p x)) z hz))
    rw [traceIdentity_20, he.sym, he.id _ (hle h1), Matrix.mul_smul, Matrix.trace_smul, Matrix.sub_mul x,
      Matrix.trace_sub, hp.sym, hp.id _ h1, one_smul, sub_self, smul_zero]
  have h1 : ∀ x, matrixInProof_44 T x ∈ M := by
    intro x
    have h2 : matrixInProof_44 T x - matrixInProof_44 p (matrixInProof_44 T x) = 0 := by
      refine I.detEqZero _ ?_
      generalize st (matrixInProof_44 T x - matrixInProof_44 p (matrixInProof_44 T x)) = y
      have h3 : ad (matrixInProof_44 e (y - matrixInProof_44 p y)) * p = 0 := vEqW_5 fun Y => by
        rw [matrixIdentity_152, matrixEqMul_57, matrixEqZero_19, hc _ _ (hp.mem Y)]
      rw [Matrix.sub_mul, Matrix.trace_sub, hp.sym, ← Matrix.trace_sub, ← Matrix.mul_sub, hK, Matrix.mul_assoc,
        h3, Matrix.mul_zero, Matrix.trace_zero]
    rw [sub_eq_zero.1 h2]
    exact hp.mem _
  refine ⟨h1, fun x => ?_, fun x hx h => ?_, fun x => ?_⟩
  · refine I.detEqZero _ ?_
    generalize st (matrixInProof_44 T (x - matrixInProof_44 p x)) = y
    have h3 : ad (matrixInProof_44 e (x - matrixInProof_44 p x)) * ad (matrixInProof_44 e y) * p = 0 := vEqW_5 fun Y => by
      rw [matrixIdentity_152, matrixIdentity_152, matrixEqMul_57, matrixEqMul_57, matrixEqZero_19, hc _ _ (hbrImpl _ (he.mem y) _ (hp.mem Y))]
    rw [hK, h3, Matrix.trace_zero]
  · refine I.xEqZero_70 hp hM (fun a ha => hbrImpl a (hle ha)) perfectFieldIsLocalRing x hx ?_
    have h2 := hK x (st x)
    rw [h, Matrix.zero_mul, Matrix.trace_zero, he.id x (hle hx), he.id _ (hle (hM x hx)), matrixMapSmulEq, matrixMapSmulEq,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul] at h2
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h2.symm).resolve_left hN)).resolve_left hN
  · refine aLeC (I.nn _) (mul_nonneg (sq_nonneg _) (I.nn _)) ?_
    conv_lhs => rw [hK]
    refine (I.traceLeCard_6 hp hM _ _).trans ?_
    have h2 := I.proj he hH x
    have h3 := I.proj he hH (st (matrixInProof_44 T x))
    rw [I.inv, Matrix.trace_mul_comm (st (matrixInProof_44 T x))] at h3
    have h4 := mul_le_mul h2 h3 (I.nn _) (mul_nonneg (sq_nonneg _) (I.nn _))
    refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)).trans (le_of_eq ?_)
    ring

theorem IsAlgebraicInlIdentityCondition.den (I : IsAlgebraicInlIdentityCondition st b) {H M : Submodule ℝ (Matrix n n ℝ)} {N N₀ : ℕ} (hN : 0 < N)
    {v v₀ : Matrix (n × n) (n × n) ℤ} (he : PrImpl H N (v.map (Int.castRingHom ℝ)))
    (hp : PrImpl M 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)))
    (hH : ∀ x ∈ H, st x ∈ H) (hM : ∀ x ∈ M, st x ∈ M) (hle : M ≤ H)
    (hbrImpl : ∀ a ∈ H, ∀ z ∈ M, a * z - z * a ∈ M)
    (perfectFieldIsLocalRing : ∀ y : Matrix n n ℝ, (∀ z ∈ M, ∀ z' ∈ M, (y * (z * z' - z' * z)).trace = 0) →
      ∀ w ∈ M, (y * w).trace = 0) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (2 * ((4 * Fintype.card (n × n) + 1) * N ^ 2)) ^ Fintype.card (n × n) ∧
      ∀ A : Matrix n n ℤ, ∃ B : Matrix n n ℤ, B.map (Int.castRingHom ℝ) ∈ M ∧ ∀ z ∈ M,
        (((D : ℝ) • A.map (Int.castRingHom ℝ) - B.map (Int.castRingHom ℝ)) * z).trace = 0 := by
  set f := Int.castRingHom ℝ with hf
  set p := (N₀ : ℝ)⁻¹ • v₀.map f with hpd
  set e := v.map f with hed
  have hs : ∀ i j : n, (single i j (1 : ℤ)).map f = single i j (1 : ℝ) := fun i j => by
    rw [Matrix.map_single, map_one]
  have hint : ∀ r q : n × n, ∃ y : ℤ,
      (y : ℝ) = (ad (matrixInProof_44 e (single q.1 q.2 1)) * ad (matrixInProof_44 e (single r.2 r.1 1)) * p).trace := by
    intro r q
    have hS : (ad (matrixInProof_44 v (single q.1 q.2 1)) * ad (matrixInProof_44 v (single r.2 r.1 1))).map f =
        ad (matrixInProof_44 e (single q.1 q.2 1)) * ad (matrixInProof_44 e (single r.2 r.1 1)) := by
      rw [Matrix.map_mul, algebraMapIdentity_2, algebraMapIdentity_2, matrixIdentity_157, matrixIdentity_157, hs, hs]
    rw [← hS]
    refine isIntegralAlgebraMap _ p (((ad (matrixInProof_44 v (single q.1 q.2 1)) * ad (matrixInProof_44 v (single r.2 r.1 1)) * v₀).trace : ℤ) / N₀)
      ?_ ?_
    · change p * (Matrix.map _ f * p) = Matrix.map _ f * p
      rw [hS]
      refine vEqW_5 fun Y => ?_
      rw [matrixIdentity_152, hp.id, one_smul]
      rw [matrixIdentity_152, matrixIdentity_152, matrixEqMul_57, matrixEqMul_57]
      exact hbrImpl _ (he.mem _) _ (hbrImpl _ (he.mem _) _ (hp.mem Y))
    · change (Matrix.map _ f * p).trace = _
      rw [hpd, Matrix.mul_smul, ← Matrix.map_mul, Matrix.trace_smul, ← AddMonoidHom.map_trace f]
      simp [hf, div_eq_inv_mul]
  choose T hT using hint
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨t1, t2, t3Impl, univPiFinset⟩ := I.sMemEval (T := (Matrix.of T).map f) (by linarith) he hp hH hM hle hbrImpl perfectFieldIsLocalRing hT
  set T' := (Matrix.of T).map f with hT'
  have hm : (0 : ℝ) ≤ Fintype.card (n × n) := Nat.cast_nonneg _
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN'
  obtain ⟨D, k, U, hD, hDle, hc, hk⟩ := cardEqMatrix (Matrix.of T) ((4 * Fintype.card (n × n) + 1) * (N : ℝ) ^ 2)
    (by nlinarith) fun z hz => by
      refine le_trans (normLeR_6 T' (fun x => (detNeAlgebraMap x * st (detNeAlgebraMap x)).trace) (4 * Fintype.card (n × n) * (N : ℝ) ^ 2)
        (by positivity) (fun x => I.nn _) (fun x hx => ?_) (fun a c x y => IsAlgebraicInlIdentityCondition.evalIffAeval a c (detNeAlgebraMap x) (detNeAlgebraMap y))
        (fun x => univPiFinset (detNeAlgebraMap x)) z hz) (by nlinarith)
      ext q
      exact congrFun (congrFun (I.detEqZero _ hx) q.1) q.2
  refine ⟨D, hD, by exact_mod_cast hDle, fun A => ⟨matrixInProof_44 (Matrix.of T * U) A, ?_, fun z hz => ?_⟩⟩
  · rw [matrixIdentity_157, Matrix.map_mul, matrixIdentity_152]
    exact t1 _
  · have hinj : ∀ j : ℕ, ∀ x ∈ M, matrixInProof_44 (T' ^ j) x = 0 → x = 0 := by
      intro j
      induction j with
      | zero => intro x _ h; rwa [pow_zero, matrixEqY_2] at h
      | succ j ih => intro x hx h; rw [pow_succ, matrixIdentity_152] at h; exact t3Impl x hx (ih _ (t1 x) h)
    have hc' : T' * U.map f = U.map f * T' := by rw [hT', ← Matrix.map_mul, hc, Matrix.map_mul]
    have hk' : T' ^ k * ((D : ℝ) • (1 : Matrix (n × n) (n × n) ℝ) - T' * U.map f) = 0 := by
      have := congrArg f.mapMatrix hk
      rw [map_mul, map_pow, map_sub, map_mul, map_zsmul, map_one, map_zero, natCast_zsmul,
        ← Nat.cast_smul_eq_nsmul ℝ] at this
      exact this
    rw [matrixIdentity_157, Matrix.map_mul]
    generalize A.map f = x
    have h1 : matrixInProof_44 ((D : ℝ) • (1 : Matrix (n × n) (n × n) ℝ) - T' * U.map f) (matrixInProof_44 p x) = 0 := by
      refine hinj k _ ?_ (by rw [← matrixIdentity_152, hk', matrixEqZero_19])
      rw [matrixIdentity_833, matrixIdentity_71, matrixEqY_2, matrixIdentity_152]
      exact M.sub_mem (M.smul_mem _ (hp.mem x)) (t1 _)
    rw [matrixIdentity_833, matrixIdentity_71, matrixEqY_2, sub_eq_zero] at h1
    have h2 : matrixInProof_44 (T' * U.map f) (x - matrixInProof_44 p x) = 0 := by rw [hc', matrixIdentity_152, t2, map_zero]
    rw [map_sub, sub_eq_zero, ← h1] at h2
    rw [h2, ← smul_sub, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub, hp.sym,
      hp.id z hz, one_smul, sub_self, smul_zero]

end SiegelModularVarieties.MapTraceTraceTheory
