import P.SiegelModularVarieties.LieNormalizers.HNDvd
import P.SiegelModularVarieties.LieNormalizers.Term
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.ThetaGaloisAction
open Matrix Complex MvPolynomial
variable {g : ℕ} {N : ℕ} {σ : ℂ ≃+* ℂ}

def EEImpl (N : ℕ) (τ : Pt g) (G : Matrix (Fin g) (Fin g) ℤ) : ℂ := ex ((matrixInProof_8 G * τ).trace / (2 * N ^ 2))
theorem addEqMul_51 (τ : Pt g) (G G' : Matrix (Fin g) (Fin g) ℤ) : EEImpl N τ (G + G') = EEImpl N τ G * EEImpl N τ G' := by
  simp [EEImpl, add_mul, add_div, addEqMul]
def MatrixTraceCondition (N : ℕ) (σ : ℂ ≃+* ℂ) (F F' : Pt g → ℂ) : Prop :=
  ∃ (Ξ : Type) (G : Ξ → Matrix (Fin g) (Fin g) ℤ) (b : Ξ → ℂ), (∀ ξ, 0 ≤ (G ξ).trace ∧ (G ξ).IsSymm) ∧
    (∀ C : ℤ, {ξ | (G ξ).trace ≤ C}.Finite) ∧ ∀ τ ∈ pNeEval g,
      HasSum (fun ξ => b ξ * EEImpl N τ (G ξ)) (F τ) ∧ HasSum (fun ξ => σ (b ξ) * EEImpl N τ (G ξ)) (F' τ)
theorem toFiniteHasSumFintype (c : ℂ) : MatrixTraceCondition (g := g) N σ (fun _ => c) (fun _ => σ c) :=
  ⟨Unit, fun _ => 0, fun _ => c, by simp, fun _ => Set.toFinite _, fun τ _ => by
    simpa [EEImpl, oneIdentity] using And.intro (hasSum_fintype fun _ : Unit => c) (hasSum_fintype fun _ : Unit => σ c)⟩
theorem MatrixTraceCondition.add {F F' H H' : Pt g → ℂ} (h : MatrixTraceCondition N σ F F') (h' : MatrixTraceCondition N σ H H') :
    MatrixTraceCondition N σ (fun τ => F τ + H τ) (fun τ => F' τ + H' τ) := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  obtain ⟨hyInProof_2, G', b', b1Impl, b2Impl, b3Impl⟩ := h'
  refine ⟨Ξ ⊕ hyInProof_2, Sum.elim G G', Sum.elim b b', by rintro (ξ | ξ) <;> simp [a1, b1Impl], fun C => ?_, fun τ hτ =>
    ⟨HasSum.sum (a3 τ hτ).1 (b3Impl τ hτ).1, HasSum.sum (a3 τ hτ).2 (b3Impl τ hτ).2⟩⟩
  refine (((a2 C).image .inl).union ((b2Impl C).image .inr)).subset ?_
  rintro (ξ | ξ) h
  exacts [Or.inl ⟨ξ, h, rfl⟩, Or.inr ⟨ξ, h, rfl⟩]
theorem hasSumInProof {Ξ : Type} {f f' : Ξ → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ ξ, f ξ = f' ξ) : HasSum f' a :=
  (_root_.funext e : f = f') ▸ h
theorem hasSumGtMul {Ξ hyInProof_2 : Type} {f : Ξ → ℂ} {f' : hyInProof_2 → ℂ} {a a' : ℂ} (h : HasSum f a) (h' : HasSum f' a') :
    HasSum (fun p : Ξ × hyInProof_2 => f p.1 * f' p.2) (a * a') :=
  h.mul h' (summable_mul_of_summable_norm h.summable.norm h'.summable.norm)
theorem MatrixTraceCondition.mul {F F' H H' : Pt g → ℂ} (h : MatrixTraceCondition N σ F F') (h' : MatrixTraceCondition N σ H H') :
    MatrixTraceCondition N σ (fun τ => F τ * H τ) (fun τ => F' τ * H' τ) := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  obtain ⟨hyInProof_2, G', b', b1Impl, b2Impl, b3Impl⟩ := h'
  refine ⟨Ξ × hyInProof_2, fun p => G p.1 + G' p.2, fun p => b p.1 * b' p.2, fun p => ⟨?_, (a1 _).2.add (b1Impl _).2⟩,
    fun C => ((a2 C).prod (b2Impl C)).subset fun p hp => ?_, fun τ hτ => ⟨?_, ?_⟩⟩
  · rw [trace_add]; exact add_nonneg (a1 _).1 (b1Impl _).1
  · have h1 : (G p.1).trace + (G' p.2).trace ≤ C := by simpa using hp
    have h2 := (a1 p.1).1
    have h3 := (b1Impl p.2).1
    exact ⟨show (G p.1).trace ≤ C by linarith, show (G' p.2).trace ≤ C by linarith⟩
  · simpa only [addEqMul_51, mul_mul_mul_comm (b _)] using hasSumGtMul (a3 τ hτ).1 (b3Impl τ hτ).1
  · simpa only [addEqMul_51, map_mul, mul_mul_mul_comm (σ (b _))] using hasSumGtMul (a3 τ hτ).2 (b3Impl τ hτ).2
theorem evalGt_37 {κ : Type} {f f' : Pt g → κ → ℂ} (h : ∀ c, MatrixTraceCondition N σ (fun τ => f τ c) fun τ => f' τ c)
    (P : MvPolynomial κ ℂ) : MatrixTraceCondition N σ (fun τ => eval (f τ) P) fun τ => eval (f' τ) (map (σ : ℂ →+* ℂ) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using toFiniteHasSumFintype c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p c hp => simpa only [map_mul, map_X, eval_X] using hp.mul (h c)
theorem MatrixTraceCondition.aevalIff (hN : 0 < N) {F F' : Pt g → ℂ} (h : MatrixTraceCondition N σ F F') (h0 : ∀ τ ∈ pNeEval g, F τ = 0) {τ : Pt g}
    (hτ : τ ∈ pNeEval g) : F' τ = 0 := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 := hasSumIdentity_2 (a3 τ hτ).1.summable.norm (fun ξ (p : Fin g × Fin g) => G ξ p.1 p.2) fun t => by
    let S : Pt g := Matrix.of fun i j => (t (i, j) : ℂ)
    have hs : τ + (N : ℂ) ^ 2 • (S + Sᵀ) ∈ pNeEval g := by
      refine ⟨hτ.1.add ((isSymm_add_transpose_self S).smul _), ?_⟩
      convert hτ.2 using 1
      ext i j; simp [S, sq]
    rw [← h0 _ hs, ← (a3 _ hs).1.tsum_eq]
    congr 1; ext ξ
    rw [mul_assoc, EEImpl, EEImpl, ← addEqMul]
    congr 2
    have e1 : (matrixInProof_8 (G ξ) * S).trace = (matrixInProof_8 (G ξ) * Sᵀ).trace := by
      rw [← trace_transpose, transpose_mul, ← matrixIdentity_75, (a1 ξ).2.eq, trace_mul_comm]
    have e2 : (matrixInProof_8 (G ξ) * Sᵀ).trace = zeroLocusGt (fun p : Fin g × Fin g => G ξ p.1 p.2) ⬝ᵥ fderivEqZero t := by
      simp [trace, mul_apply, dotProduct, matrixMatrixEq, fderivEqZero, S, matrixIdentity_70, Fintype.sum_prod_type]
    rw [mul_add, mul_smul_comm, mul_add, trace_add, trace_smul, trace_add, e1, e2, smul_eq_mul]
    field_simp; ring
  have h2 := ((Equiv.sigmaFiberEquiv G).hasSum_iff.2 (a3 τ hτ).2).sigma (g := fun _ => 0) fun G₀ => by
    have : Fintype {ξ // G ξ = G₀} := ((a2 G₀.trace).subset fun ξ (h : G ξ = G₀) => h ▸ le_refl (G ξ).trace).fintype
    have h3 : HasSum (fun ξ : {ξ // G ξ = G₀} => b ξ * EEImpl N τ G₀) 0 := by
      refine (hasSum_subtype_iff_indicator (s := {ξ | G ξ = G₀}) (f := fun ξ => b ξ * EEImpl N τ G₀)).2 ?_
      refine hasSumInProof (h1 fun p => G₀ p.1 p.2) fun ξ => ?_
      by_cases h : G ξ = G₀
      · simp [h]
      · rw [Set.indicator_of_notMem (s := {ξ | G ξ = G₀}) h, if_neg fun h' => h (by ext i j; exact (congrFun h' (i, j)).symm)]
    have h4 := (hasSum_fintype _).unique h3
    rw [← Finset.sum_mul, mul_eq_zero_iff_right (show EEImpl N τ G₀ ≠ 0 from valueNeZero _)] at h4
    have h5 := hasSum_fintype fun ξ : {ξ // G ξ = G₀} => σ (b ξ) * EEImpl N τ G₀
    rw [← Finset.sum_mul, ← map_sum, h4, map_zero, zero_mul] at h5
    refine hasSumInProof h5 fun ξ => ?_
    simp [ξ.2]
  exact h2.unique hasSum_zero

def ringHomEqSupport (g : ℕ) (k : ℤ) : matrixSymplecticGroup g ℤ := fromBlocks (k • 1) 0 0 1
theorem inlIdentity_92 (k : ℤ) (y : idealMvPowerSeries_2 g → ℤ) : (ringHomEqSupport g k *ᵥ y) ∘ .inl = k • (y ∘ .inl) := by
  simp [ringHomEqSupport, fromBlocks_mulVec, smul_mulVec, -zsmul_eq_mul]
theorem inrIdentity_49 (k : ℤ) (y : idealMvPowerSeries_2 g → ℤ) : (ringHomEqSupport g k *ᵥ y) ∘ .inr = y ∘ .inr := by simp [ringHomEqSupport, fromBlocks_mulVec]
theorem singleEqDiagonal_2 : ringHomEqSupport g 1 = 1 := by simp [ringHomEqSupport]
theorem termEqInr (hN : 0 < N) (τ : Pt g) (y : idealMvPowerSeries_2 g → ℤ) (k : ℤ) (n : Fin g → ℤ) :
    term τ ((N : ℂ)⁻¹ • zeroLocusGt (ringHomEqSupport g k *ᵥ y)) n =
      ex ((2 * ((N : ℤ) • n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) : ℤ) * (k / (2 * N ^ 2 : ℕ))) *
        EEImpl N τ (vecMulVec ((N : ℤ) • n - y ∘ .inr) ((N : ℤ) • n - y ∘ .inr)) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e1 : ((N : ℂ)⁻¹ • zeroLocusGt (ringHomEqSupport g k *ᵥ y)) ∘ .inl = (N : ℂ)⁻¹ • (k : ℂ) • zeroLocusGt (y ∘ .inl) := by
    rw [← matrixMatrixEq_2, ← inlIdentity_92]; rfl
  have e2 : ((N : ℂ)⁻¹ • zeroLocusGt (ringHomEqSupport g k *ᵥ y)) ∘ .inr = (N : ℂ)⁻¹ • zeroLocusGt (y ∘ .inr) := by rw [← inrIdentity_49 k y]; rfl
  have e3Impl : zeroLocusGt n - (N : ℂ)⁻¹ • zeroLocusGt (y ∘ .inr) = (N : ℂ)⁻¹ • zeroLocusGt ((N : ℤ) • n - y ∘ .inr) := by
    rw [map_sub, matrixMatrixEq_2, smul_sub, Int.cast_natCast, inv_smul_smul₀ hN']
  rw [term, e1, e2, e3Impl, EEImpl, ← addEqMul]
  generalize (N : ℤ) • n - y ∘ .inr = w
  have e4 : (matrixInProof_8 (vecMulVec w w) * τ).trace = zeroLocusGt w ⬝ᵥ τ *ᵥ zeroLocusGt w := by
    rw [trace_mul_comm]
    simp [trace, mul_apply, dotProduct, mulVec, matrixMatrixEq, matrixIdentity_70, vecMulVec_apply, Finset.mul_sum, mul_comm,
      mul_left_comm]
  congr 1
  simp only [e4, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProductIsSymmEq]
  generalize w ⬝ᵥ (y ∘ .inl) = p
  generalize (y ∘ Sum.inr) ⬝ᵥ (y ∘ .inl) = q
  push_cast; field_simp; ring
theorem intermediateFieldGt_7 (hN : 0 < N) {k : ℤ} (hk : σ (ex (1 / (2 * N ^ 2 : ℕ))) = ex (k / (2 * N ^ 2 : ℕ))) (y : idealMvPowerSeries_2 g → ℤ) :
    MatrixTraceCondition N σ (fun τ => intermediateFieldInProof_2 τ ((N : ℂ)⁻¹ • zeroLocusGt y)) fun τ => intermediateFieldInProof_2 τ ((N : ℂ)⁻¹ • zeroLocusGt (ringHomEqSupport g k *ᵥ y)) := by
  have ht : ∀ w : Fin g → ℤ, (vecMulVec w w).trace = ∑ i, w i * w i := fun w => rfl
  refine ⟨Fin g → ℤ, fun n => vecMulVec ((N : ℤ) • n - y ∘ .inr) ((N : ℤ) • n - y ∘ .inr), fun n =>
    ex ((2 * ((N : ℤ) • n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) : ℤ) * (1 / (2 * N ^ 2 : ℕ))),
    fun n => ⟨Finset.sum_nonneg fun i _ => mul_self_nonneg _, transpose_vecMulVec _ _⟩, fun C => ?_, fun τ hτ => ⟨?_, ?_⟩⟩
  · refine ((Set.finite_Icc (fun _ : Fin g => -C) fun _ => C).preimage (f := fun n : Fin g → ℤ => (N : ℤ) • n - y ∘ .inr)
      fun a _ b _ h => smul_right_injective _ (Int.natCast_ne_zero.2 hN.ne') (sub_left_injective h)).subset fun n hn => ?_
    rw [Set.mem_setOf_eq, ht] at hn
    rw [Set.mem_preimage]
    generalize (N : ℤ) • n - y ∘ .inr = w at hn ⊢
    have := fun i => (Finset.single_le_sum (fun i _ => mul_self_nonneg (w i)) (Finset.mem_univ i)).trans hn
    exact ⟨fun i => by nlinarith [this i, Int.le_self_sq (-w i)], fun i => by nlinarith [this i, Int.le_self_sq (w i)]⟩
  · have := (summableGtTerm hτ ((N : ℂ)⁻¹ • zeroLocusGt y)).of_norm.hasSum
    refine hasSumInProof this fun n => ?_
    have := termEqInr hN τ y 1 n
    rwa [singleEqDiagonal_2, one_mulVec, Int.cast_one] at this
  · have := (summableGtTerm hτ ((N : ℂ)⁻¹ • zeroLocusGt (ringHomEqSupport g k *ᵥ y))).of_norm.hasSum
    refine hasSumInProof this fun n => ?_
    rw [termEqInr hN, mulIdentity_220 hk]

end SiegelModularVarieties.ThetaGaloisAction
