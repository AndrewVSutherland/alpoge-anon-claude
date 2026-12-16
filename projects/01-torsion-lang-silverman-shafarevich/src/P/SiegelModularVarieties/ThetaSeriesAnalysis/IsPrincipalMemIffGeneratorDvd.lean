import P.SiegelModularVarieties.ThetaSeriesAnalysis.MulMem
import P.SiegelModularVarieties.ThetaSeriesAnalysis.ProductSubmodules

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.GaussianRealDistCondition
open Matrix Finset ThetaFunctions.N MvPolynomial

theorem pNeNatDegree (q C : ℤ) {k : ℕ} (hk : k ≠ 0) :
    ∃ r : ℤ, r ∣ q ∧ q ∣ C * r ^ k ∧ ∀ t, q ∣ C * t ^ k → r ∣ t := by
  let I : Ideal ℤ :=
    { carrier := {t | q ∣ C * t ^ k}
      add_mem' := fun {a b} ha hb => by
        obtain ⟨g, a', b', hab, rfl, rfl⟩ : ∃ g a' b' : ℤ, IsCoprime a' b' ∧ a = g * a' ∧ b = g * b' := by
          obtain ⟨a', b', h1, h2, h3⟩ := extract_gcd a b
          exact ⟨_, a', b', (gcd_isUnit_iff _ _).1 h3, h1, h2⟩
        obtain ⟨x, y, e⟩ := hab.pow (m := k) (n := k)
        have : q ∣ C * g ^ k := by
          convert dvd_add (Dvd.dvd.mul_left ha x) (Dvd.dvd.mul_left hb y) using 1
          rw [mul_pow, mul_pow]; linear_combination -C * g ^ k * e
        show q ∣ _
        rw [← mul_add, mul_pow, ← mul_assoc]; exact this.mul_right _
      zero_mem' := by simp [hk]
      smul_mem' := fun c a ha => by
        show q ∣ _
        rw [smul_eq_mul, mul_pow, mul_left_comm]; exact Dvd.dvd.mul_left ha _ }
  refine ⟨Submodule.IsPrincipal.generator I, (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 ?_,
    Submodule.IsPrincipal.generator_mem I, fun t ht => (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 ht⟩
  exact (dvd_pow_self q hk).mul_left C

section Size
variable {σ : Type} {N : ℕ}

def tendstoGtAtTop_2 (N k : ℕ) (p : MvPolynomial σ ℤ) : Prop := TotalDegreeCondition k ((N + 4) ^ k) p

theorem tendstoGtAtTop_2.mono {a b : ℕ} {p : MvPolynomial σ ℤ} (h : tendstoGtAtTop_2 N a p) (hab : a ≤ b) : tendstoGtAtTop_2 N b p :=
  TotalDegreeCondition.mono h hab (Nat.pow_le_pow_right (by omega) hab)
theorem tendstoGtAtTop_2.X (i : σ) : tendstoGtAtTop_2 N 1 (X i) := (TotalDegreeCondition.X i).mono le_rfl (by rw [pow_one]; omega)
theorem tendstoGtAtTop_2.ackMembership : tendstoGtAtTop_2 N 0 (1 : MvPolynomial σ ℤ) := TotalDegreeCondition.ackMembership
theorem tendstoGtAtTop_2.mul {a b : ℕ} {p q : MvPolynomial σ ℤ} (hp : tendstoGtAtTop_2 N a p) (hq : tendstoGtAtTop_2 N b q) : tendstoGtAtTop_2 N (a + b) (p * q) :=
  (TotalDegreeCondition.mul hp hq).mono le_rfl (pow_add _ _ _).ge
theorem tendstoGtAtTop_2.intermediateFieldGt {a : ℕ} {p q : MvPolynomial σ ℤ} (hp : tendstoGtAtTop_2 N a p) (hq : tendstoGtAtTop_2 N a q) : tendstoGtAtTop_2 N (a + 1) (p - q) :=
  (TotalDegreeCondition.intermediateFieldGt hp hq).mono (by omega) (by rw [pow_succ]; nlinarith [Nat.zero_le ((N + 4) ^ a)])
theorem tendstoGtAtTop_2.mprInProof {ι : Type} [Fintype ι] {a j : ℕ} {p : ι → MvPolynomial σ ℤ} (hj : Fintype.card ι ≤ N ^ j)
    (h : ∀ i, tendstoGtAtTop_2 N a (p i)) : tendstoGtAtTop_2 N (a + j) (∑ i, p i) :=
  (TotalDegreeCondition.mprInProof univ fun i _ => h i).mono (by omega) (by
    rw [sum_const, smul_eq_mul, pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (hj.trans (Nat.pow_le_pow_left (by omega) _)))
theorem tendstoGtAtTop_2.small {k : ℕ} {p : MvPolynomial σ ℤ} (h : tendstoGtAtTop_2 N k p) (hk : k ≤ 2 * N + 9) :
    TotalDegreeCondition ((N + 4) * (2 * N + 9)) (2 ^ ((N + 4) * (2 * N + 9))) p :=
  TotalDegreeCondition.mono (h.mono hk) (Nat.le_mul_of_pos_left _ (by omega))
    (by rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

variable {n : Type} [Fintype n] [DecidableEq n] {a b : ℕ} {P Q : Matrix n n (MvPolynomial σ ℤ)}

def ExpCondition_3 (k : ℕ) (P : Matrix n n (MvPolynomial σ ℤ)) : Prop := ∀ i j, tendstoGtAtTop_2 (Fintype.card n) k (P i j)

omit [DecidableEq n] in
theorem ExpCondition_3.mul (hP : ExpCondition_3 a P) (hQ : ExpCondition_3 b Q) : ExpCondition_3 (a + b + 1) (P * Q) := fun i j =>
  tendstoGtAtTop_2.mprInProof (pow_one _).ge fun k => (hP i k).mul (hQ k j)
omit [DecidableEq n] in
theorem ExpCondition_3.intermediateFieldGt (hP : ExpCondition_3 a P) (hQ : ExpCondition_3 a Q) : ExpCondition_3 (a + 1) (P - Q) := fun i j => (hP i j).intermediateFieldGt (hQ i j)
omit [DecidableEq n] in
theorem ExpCondition_3.trace (hP : ExpCondition_3 a P) : tendstoGtAtTop_2 (Fintype.card n) (a + 1) P.trace := tendstoGtAtTop_2.mprInProof (pow_one _).ge fun k => hP k k
theorem ExpCondition_3.aevalEqU {e : n × n → Matrix n n (MvPolynomial σ ℤ)} (he : ∀ p, ExpCondition_3 1 (e p)) (hP : ExpCondition_3 a P) :
    ExpCondition_3 (a + 4) (P - productSubmodules e P) := fun i j => by
  refine ((hP i j).mono (by omega : a ≤ a + 1 + 2)).intermediateFieldGt ?_
  rw [productSubmodules, Matrix.sum_apply]
  exact tendstoGtAtTop_2.mprInProof (by simp [sq]) fun p => (hP p.1 p.2).mul (he p i j)
theorem ExpCondition_3.pow (hP : ExpCondition_3 1 P) (k : ℕ) : ExpCondition_3 (2 * k) (P ^ k) := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    exacts [tendstoGtAtTop_2.ackMembership, TotalDegreeCondition.aevalIff _ _]
  | succ k ih => rw [pow_succ]; exact ih.mul hP
theorem ExpCondition_3.det (hP : ExpCondition_3 1 P) : tendstoGtAtTop_2 (Fintype.card n) (2 * Fintype.card n) P.det :=
  (TotalDegreeCondition.det hP).mono (by omega) (by
    rw [pow_one, two_mul, pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))

end Size

variable {n : Type} [Fintype n] [DecidableEq n]

def kkImpl (N : ℕ) : ℕ := valuationLePow ((N * N + (N * N + 3)) * (N * N) + 1) ((N + 4) * (2 * N + 9))

theorem spec {e b : n × n → Matrix n n ℤ} {u x a : Matrix n n ℤ} {q : ℤ} (hu : IsCoprime u.det q)
    (hl : ∀ p p', e p * e p' - e p' * e p = productSubmodules e (e p * e p' - e p' * e p)) (hb : ∀ p, b p = productSubmodules e (b p))
    (hn : ∀ p i j, q ∣ (u * e p - b p * u) i j) (hx : x = productSubmodules e x) (ha : a = productSubmodules e a) :
    ((∀ p, q ∣ (e p * x).trace) →
      q ∣ (2 ^ kkImpl (Fintype.card n)).factorial * (u * (a * x - x * a)).trace ^ kkImpl (Fintype.card n)) ∧
    ((∀ p i j, q ∣ (e p * x - x * e p) i j) → (∀ i j, q ∣ (x ^ Fintype.card n) i j) →
      q ∣ (2 ^ kkImpl (Fintype.card n)).factorial * (u * x).trace ^ kkImpl (Fintype.card n)) := by
  obtain ⟨v, v', hvImpl⟩ := hu
  let μ := (n × n) ⊕ (n × n) ⊕ Fin 3
  let σ := Option (μ × n × n)
  let D : μ → Matrix n n ℤ := Sum.elim e (Sum.elim b ![u, x, a])
  let V : μ → Matrix n n (MvPolynomial σ ℤ) := fun k => of fun i j => X (some (k, i, j))
  have hV : ∀ k, ExpCondition_3 1 (V k) := fun k i j => tendstoGtAtTop_2.X _
  let pt : σ → ℤ := fun o => o.elim v fun p => D p.1 p.2.1 p.2.2
  let φ : MvPolynomial σ ℤ →+* ℤ := (aeval pt).toRingHom
  have hφ : ∀ k, φ.mapMatrix (V k) = D k := fun k => Matrix.ext fun i j => aeval_X pt _
  have tr : ∀ {A : Type} [CommRing A] (ψ : MvPolynomial σ ℤ →+* A) (P : Matrix n n (MvPolynomial σ ℤ)),
      ψ P.trace = (ψ.mapMatrix P).trace := fun ψ P => by simp [Matrix.trace]
  have main : ∀ f k, tendstoGtAtTop_2 (Fintype.card n) k f → k ≤ 2 * Fintype.card n + 9 →
      (∀ (ψ : MvPolynomial σ ℤ →+* ℂ) (N : Submodule ℂ (Matrix n n ℂ)),
        (∀ E k, tendstoGtAtTop_2 (Fintype.card n) k E → k ≤ 2 * Fintype.card n + 9 → q ∣ φ E → ψ E = 0) →
        (∀ P k, ExpCondition_3 k P → k ≤ 2 * Fintype.card n + 9 → (∀ i j, q ∣ φ.mapMatrix P i j) → ψ.mapMatrix P = 0) →
        (∀ w ∈ N, w ∈ Submodule.span ℂ (Set.range fun p => ψ.mapMatrix (V (.inl p)))) →
        (∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N) → IsUnit (ψ.mapMatrix (V (.inr (.inr 0)))).det →
        (∀ a ∈ N, ∃ b ∈ N, ψ.mapMatrix (V (.inr (.inr 0))) * a = b * ψ.mapMatrix (V (.inr (.inr 0)))) →
        ψ.mapMatrix (V (.inr (.inr 1))) ∈ N → ψ.mapMatrix (V (.inr (.inr 2))) ∈ N → ψ f = 0) →
      q ∣ (2 ^ kkImpl (Fintype.card n)).factorial * φ f ^ kkImpl (Fintype.card n) := fun f k hf hk H => by
    obtain ⟨c, c0, c1, c2⟩ := qDvdAeval _ {E | TotalDegreeCondition _ _ E ∧ q ∣ φ E} f (fun E hE => hE.1) (hf.small hk) fun z hz => by
      let ψ : MvPolynomial σ ℤ →+* ℂ := (aeval z).toRingHom
      have t1 : ∀ E k, tendstoGtAtTop_2 (Fintype.card n) k E → k ≤ 2 * Fintype.card n + 9 → q ∣ φ E → ψ E = 0 :=
        fun E k h1 h2 h3 => hz E ⟨h1.small h2, h3⟩
      have t2 : ∀ P k, ExpCondition_3 k P → k ≤ 2 * Fintype.card n + 9 → (∀ i j, q ∣ φ.mapMatrix P i j) → ψ.mapMatrix P = 0 :=
        fun P k h1 h2 h3 => Matrix.ext fun i j => t1 _ k (h1 i j) h2 (h3 i j)
      have t3Impl : ∀ P k, ExpCondition_3 k P → k ≤ 4 → φ.mapMatrix P = productSubmodules e (φ.mapMatrix P) →
          ψ.mapMatrix P ∈ submoduleMatrix_2 fun p => ψ.mapMatrix (V (.inl p)) := fun P k h1 h2 h3 => by
        have := t2 _ _ (ExpCondition_3.aevalEqU (fun p => hV (.inl p)) h1) (by omega) fun i j => by
          rw [map_sub, mapMatrixEqProductSubmodules, show (fun p => φ.mapMatrix (V (.inl p))) = e from funext fun p => hφ _, ← h3, sub_self]
          exact dvd_zero q
        rwa [map_sub, mapMatrixEqProductSubmodules, sub_eq_zero] at this
      refine H ψ _ t1 t2 (fun w => wMemSubmodule) (fun a ha b hb => mulMemW ?_ (wMemSubmodule ha) (wMemSubmodule hb)) ?_
        (fun a ha => mulIdentity_589 _ ?_ (wMemSubmodule ha)) (t3Impl _ 1 (hV _) (by omega) (by rw [hφ]; exact hx))
        (t3Impl _ 1 (hV _) (by omega) (by rw [hφ]; exact ha))
      · rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
        simpa only [map_sub, map_mul] using t3Impl _ _ (((hV (.inl p)).mul (hV (.inl p'))).intermediateFieldGt ((hV (.inl p')).mul
          (hV (.inl p)))) le_rfl (by simp only [map_sub, map_mul, hφ]; exact hl p p')
      · have := t1 _ _ (((tendstoGtAtTop_2.X none).mul (hV (.inr (.inr 0))).det).intermediateFieldGt (tendstoGtAtTop_2.ackMembership.mono (Nat.zero_le _))) (by omega)
          ⟨-v', by
            rw [map_sub, map_mul, map_one, RingHom.map_det, hφ, show φ (X none) = v from aeval_X pt _]
            change v * u.det - 1 = _
            linear_combination hvImpl⟩
        rw [map_sub, map_mul, map_one, RingHom.map_det, sub_eq_zero] at this
        exact IsUnit.of_mul_eq_one_right _ this
      · rintro _ ⟨p, rfl⟩
        refine ⟨_, t3Impl _ 1 (hV (.inr (.inl p))) (by omega) (by rw [hφ]; exact hb p), ?_⟩
        have := t2 _ _ (((hV (.inr (.inr 0))).mul (hV (.inl p))).intermediateFieldGt ((hV (.inr (.inl p))).mul
          (hV (.inr (.inr 0))))) (by omega) (by simp only [map_sub, map_mul, hφ]; exact hn p)
        rwa [map_sub, map_mul, map_mul, sub_eq_zero] at this
    have hc : valuationLePow (Fintype.card σ) ((Fintype.card n + 4) * (2 * Fintype.card n + 9)) = kkImpl (Fintype.card n) := by
      simp [kkImpl, σ, μ]
    rw [hc] at c1 c2
    exact (c2 pt q fun E hE => hE.2).trans (mul_dvd_mul_right
      (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 c0) c1))) _)
  constructor
  · intro h
    have := main _ _ ((hV (.inr (.inr 0))).mul (((hV (.inr (.inr 2))).mul (hV (.inr (.inr 1)))).intermediateFieldGt
      ((hV (.inr (.inr 1))).mul (hV (.inr (.inr 2)))))).trace (by omega) fun ψ N t1 _ sp lie u0 u1 hx' ha' => by
        simp only [tr, map_sub, map_mul]
        refine maxFactorial lie u0 u1 ha' hx' fun w hw => traceEqZero_3 ?_ (sp w hw)
        rintro _ ⟨p, rfl⟩
        simpa only [tr, map_mul] using t1 _ _ ((hV (.inl p)).mul (hV (.inr (.inr 1)))).trace (by omega)
          (by simp only [tr, map_mul, hφ]; exact h p)
    simp only [tr, map_sub, map_mul, hφ] at this
    exact this
  · intro h h'
    have := main _ _ ((hV (.inr (.inr 0))).mul (hV (.inr (.inr 1)))).trace (by omega)
      fun ψ N _ t2 sp _ u0 u1 hx' _ => by
        simp only [tr, map_mul]
        refine traceEqZero u0 u1 hx' (fun w hw => sub_eq_zero.1 (mulMemW (W := ⊥) ?_ (sp w hw)
          (Submodule.mem_span_singleton_self _))) ⟨Fintype.card n, ?_⟩
        · rintro _ ⟨p, rfl⟩ _ rfl
          simpa only [map_sub, map_mul, Submodule.mem_bot] using t2 _ _ (((hV (.inl p)).mul (hV (.inr (.inr 1)))).intermediateFieldGt
            ((hV (.inr (.inr 1))).mul (hV (.inl p)))) (by omega) (by simp only [map_sub, map_mul, hφ]; exact h p)
        · rw [← map_pow]
          exact t2 _ _ ((hV (.inr (.inr 1))).pow _) (by omega) (by simp only [map_pow, hφ]; exact h')
    simp only [tr, map_mul, hφ] at this
    exact this

def isPrincipalInProof (N : ℕ) : ℕ := 2 ^ kkImpl N + N + (kkImpl N + 2) ^ 2

theorem sizeBound {W : Submodule ℚ (Matrix n n ℚ)} {U δ q} (h : OrderReductionHypotheses W U δ q) (q0 : q ≠ 0) {x} (hx : isAdicCompleteIdeal x ∈ W)
    (ht : ∀ w, isAdicCompleteIdeal w ∈ W → q ∣ (w * x).trace) : ∃ r, r ∣ q ∧ (∀ i j, r ∣ x i j) ∧
      (IsUnit r → q ∣ ((isPrincipalInProof (Fintype.card n)).factorial * δ) ^ isPrincipalInProof (Fintype.card n)) := by
  obtain ⟨e, e1, e2, e3Impl⟩ := fieldIdentity W
  have colIdentity : ∀ a b, isAdicCompleteIdeal a ∈ W → isAdicCompleteIdeal b ∈ W → isAdicCompleteIdeal (a * b - b * a) ∈ W := fun a b ha hb => by
    rw [map_sub, map_mul, map_mul]; exact h.lie _ ha _ hb
  choose b b1Impl b2Impl using fun u hu p => h.inlEqMvPolynomial u hu _ (e1 p)
  have sp := fun r (hr : r ∣ q) u (hu : u ∈ U) a (ha : isAdicCompleteIdeal a ∈ W) =>
    spec (e := e) (x := x) (a := a) ((h.unit u hu).of_isCoprime_of_dvd_right hr)
      (fun p p' => e2 _ (colIdentity _ _ (e1 p) (e1 p'))) (fun p => e2 _ (b1Impl u hu p)) (fun p i j => hr.trans (b2Impl u hu p i j))
      (e2 x hx) (e2 a ha)
  clear b1Impl b2Impl
  have hK : kkImpl (Fintype.card n) ≠ 0 := Nat.succ_ne_zero _
  have c1 : 2 ^ kkImpl (Fintype.card n) ≤ isPrincipalInProof (Fintype.card n) := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have c2 : Fintype.card n ≤ isPrincipalInProof (Fintype.card n) := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have c3Impl : (kkImpl (Fintype.card n) + 2) ^ 2 ≤ isPrincipalInProof (Fintype.card n) := Nat.le_add_left _ _
  have d1 := Int.natCast_dvd_natCast.2 (Nat.factorial_dvd_factorial c1)
  have d2 := Int.natCast_dvd_natCast.2 (Nat.factorial_dvd_factorial c2)
  generalize kkImpl (Fintype.card n) = K at *
  generalize isPrincipalInProof (Fintype.card n) = c at *
  obtain ⟨q1Impl, a1, a2, a3⟩ := pNeNatDegree q (2 ^ K).factorial hK
  obtain ⟨q2Impl, b1Impl, b2Impl, b3Impl⟩ := pNeNatDegree q1Impl δ one_ne_zero
  obtain ⟨q3Impl, f1, f2, f3Impl⟩ := pNeNatDegree q2Impl (Fintype.card n).factorial one_ne_zero
  obtain ⟨q4Impl, g1, g2, continuousLinearMapInProof⟩ := pNeNatDegree q3Impl (2 ^ K).factorial hK
  obtain ⟨q5, k1Impl, k2Impl, k3⟩ := pNeNatDegree q4Impl δ one_ne_zero
  simp only [pow_one] at b2Impl b3Impl f2 f3Impl k2Impl k3
  have s1 : ∀ p i j, q2Impl ∣ (e p * x - x * e p) i j := fun p i j => b3Impl _ (h.sep q1Impl a1 _ (colIdentity _ _ (e1 p) hx)
    (fun u hu => a3 _ ((sp q dvd_rfl u hu _ (e1 p)).1 fun p => ht _ (e1 p))) i j)
  obtain ⟨m, cc, m0, hm⟩ := h.colIdentity e3Impl hx
  have h3 : q3Impl ∣ q := f1.trans (b1Impl.trans a1)
  have s2 : ∀ i j, q3Impl ∣ (x ^ Fintype.card n) i j := fun i j => f3Impl _ (qDvdCard (fun p => e2 _ (e1 p))
    (ne_zero_of_dvd_ne_zero q0 (b1Impl.trans a1)) (fun p => e2 _ (colIdentity _ _ hx (e1 p))) s1 m0 hm i j)
  refine ⟨q5, k1Impl.trans (g1.trans h3), fun i j => k3 _ (h.sep q4Impl (g1.trans h3) x hx (fun u hu => continuousLinearMapInProof _
    ((sp q3Impl h3 u hu x hx).2 (fun p i j => f1.trans (s1 p i j)) s2)) i j), fun hu => ?_⟩
  have univPiFinset : q4Impl ∣ δ := (hu.dvd_mul_right).1 k2Impl
  have t3Impl : q3Impl ∣ c.factorial * δ ^ K := g2.trans (mul_dvd_mul d1 (pow_dvd_pow_of_dvd univPiFinset _))
  have t1 : q1Impl ∣ δ * (c.factorial * (c.factorial * δ ^ K)) := b2Impl.trans (mul_dvd_mul_left _ (f2.trans (mul_dvd_mul d2 t3Impl)))
  refine (a2.trans (mul_dvd_mul d1 (pow_dvd_pow_of_dvd t1 _))).trans ?_
  rw [show (c.factorial : ℤ) * (δ * (c.factorial * (c.factorial * δ ^ K))) ^ K =
    (c.factorial : ℤ) ^ (2 * K + 1) * δ ^ (K * K + K) by ring, mul_pow]
  exact mul_dvd_mul (pow_dvd_pow _ (by nlinarith)) (pow_dvd_pow _ (by nlinarith))

theorem rangeEqIdeal (W : Submodule ℚ (Matrix n n ℚ)) (δ : ℤ) (k : ℕ) : ∀ U q x, q.natAbs = k → OrderReductionHypotheses W U δ q → q ≠ 0 →
    isAdicCompleteIdeal x ∈ W → (∀ w, isAdicCompleteIdeal w ∈ W → q ∣ (w * x).trace) →
    ∀ i j, q ∣ ((isPrincipalInProof (Fintype.card n)).factorial * δ) ^ isPrincipalInProof (Fintype.card n) * x i j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U q x hk h q0 hx ht i j
    obtain ⟨r, ⟨q', rfl⟩, r2, addBound⟩ := sizeBound h q0 hx ht
    by_cases hr : IsUnit r
    · exact (addBound hr).mul_right _
    choose y hy using r2
    obtain rfl : x = r • of y := Matrix.ext hy
    have tendstoGtAtTop : r ≠ 0 := left_ne_zero_of_mul q0
    have hRightNeZeroOfMulDistinct : q' ≠ 0 := right_ne_zero_of_mul q0
    have lt : q'.natAbs < k := by
      rw [← hk, Int.natAbs_mul]
      have := mt Int.isUnit_iff_natAbs_eq.2 hr
      have := Int.natAbs_pos.2 tendstoGtAtTop
      have := Int.natAbs_pos.2 hRightNeZeroOfMulDistinct
      nlinarith [show 2 ≤ r.natAbs by omega]
    have := ih _ lt _ q' (of y) rfl (h.mono (dvd_mul_left q' r)) hRightNeZeroOfMulDistinct
      (by rwa [mapZsmulCastSmulEqZsmulEq, Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 tendstoGtAtTop)] at hx)
      (fun w hw => by
        have := ht w hw
        rwa [mul_smul_comm, trace_smul, smul_eq_mul, mul_dvd_mul_iff_left tendstoGtAtTop] at this) i j
    rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_dvd_mul_left r this

end SiegelOptimalBounds.GaussianRealDistCondition
